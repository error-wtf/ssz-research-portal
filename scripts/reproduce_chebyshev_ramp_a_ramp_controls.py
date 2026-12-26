#!/usr/bin/env python3
"""Fail-closed construction and negative controls for a_ramp-6b7a7389f5.

Positive construction checks import a freshly compiled ChebyshevRamp and verify
exact algebraic properties of RH.ChebyshevRamp.A_ramp (vanishing for X <= 1,
A_ramp 2 = 0, A_ramp 3 = log 2 / 6, nonnegativity for X > 0). A separate
IndependentChain module imports only Mathlib (never ChebyshevRamp) and
reconstructs the ramp definition and exact integral identity independently.
Isolated negative controls require strict rejection of sorry and of a single
sign mutation in A_ramp, plus detection/whitelist rejection of an injected
axiom. Two official invocations must be byte-identical.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
PACKAGES = ROOT.parent / "math-verify" / ".lake" / "packages"
LEAN = ROOT.parent / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0-rc4" / "bin" / "lean"
EVIDENCE = ROOT / "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
TARGET_INPUTS = EVIDENCE / "reproduction-inputs.json"
CONTROLS = EVIDENCE / "negative-controls"
CONTROL_INPUTS = CONTROLS / "reproduction-inputs.json"
PIN = ROOT / "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"
UNIT = "a_ramp-6b7a7389f5"
TARGET = "RH.ChebyshevRamp.A_ramp"
SOURCE_REL = "forschung/riemann/prim-inversion/ChebyshevRamp.lean"

CONSTRUCTION_SOURCE = """import ChebyshevRamp

open scoped BigOperators

namespace ChebyshevRampARampControls

theorem target_eq_zero_of_le_one {X : ℝ} (hX : X ≤ 1) :
    RH.ChebyshevRamp.A_ramp X = 0 := by
  unfold RH.ChebyshevRamp.A_ramp
  by_cases hlt : X < 1
  · have hfl : Nat.floor X = 0 := Nat.floor_eq_zero.mpr hlt
    rw [hfl]
    simp
  · have heq : X = 1 := le_antisymm hX (not_lt.mp hlt)
    subst heq
    have hfl : Nat.floor (1 : ℝ) = 1 := by norm_num
    rw [hfl]
    simp [ArithmeticFunction.vonMangoldt_apply_one]

theorem target_at_two_eq_zero :
    RH.ChebyshevRamp.A_ramp 2 = 0 := by
  unfold RH.ChebyshevRamp.A_ramp
  have hfl : Nat.floor (2 : ℝ) = 2 := by norm_num
  rw [hfl]
  have hset : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hset]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

theorem target_at_three :
    RH.ChebyshevRamp.A_ramp 3 = Real.log 2 / 6 := by
  unfold RH.ChebyshevRamp.A_ramp
  have hfl : Nat.floor (3 : ℝ) = 3 := by norm_num
  rw [hfl]
  have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hset]
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  simp [ArithmeticFunction.vonMangoldt_apply_one, h2]
  ring

theorem target_nonneg {X : ℝ} (hX : 0 < X) :
    0 ≤ RH.ChebyshevRamp.A_ramp X := by
  unfold RH.ChebyshevRamp.A_ramp
  refine Finset.sum_nonneg fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ Nat.floor X := (Finset.mem_Icc.mp hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hn_leX : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp hnN
  have hlam : 0 ≤ ArithmeticFunction.vonMangoldt n :=
    ArithmeticFunction.vonMangoldt_nonneg
  have hinv : 1 / X ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hn_leX
  exact mul_nonneg hlam (sub_nonneg.mpr hinv)

end ChebyshevRampARampControls
"""

INDEPENDENT_SOURCE = """import Mathlib

open MeasureTheory Filter Set
open scoped BigOperators

noncomputable section
namespace ChebyshevRampIndependentChain

def psiAlt (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n

def aRampAlt (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor X),
    ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X)

theorem independent_aRampAlt_at_three :
    aRampAlt 3 = Real.log 2 / 6 := by
  unfold aRampAlt
  have hfl : Nat.floor (3 : ℝ) = 3 := by norm_num
  rw [hfl]
  have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hset]
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  simp [ArithmeticFunction.vonMangoldt_apply_one, h2]
  ring

theorem independent_aRampAlt_nonneg {X : ℝ} (hX : 0 < X) :
    0 ≤ aRampAlt X := by
  unfold aRampAlt
  refine Finset.sum_nonneg fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ Nat.floor X := (Finset.mem_Icc.mp hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hn_leX : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp hnN
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos hn_leX))

theorem independent_ramp_integral_no_target {X : ℝ} (hX : 1 ≤ X) :
    aRampAlt X = ∫ t in (1 : ℝ)..X, psiAlt t / t ^ 2 := by
  let N := Nat.floor X
  have hint_ind : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume 1 X := by
    intro n _
    have hcont : IntervalIntegrable (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) volume 1 X := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    exact ⟨hcont.1.indicator measurableSet_Ici, hcont.2.indicator measurableSet_Ici⟩
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X) =
        ∫ t in (1 : ℝ)..X,
          Set.indicator (Set.Ici (n : ℝ))
            (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_leX : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hnN
    have h1n : IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume 1 (n : ℝ) := by
      have hc : IntervalIntegrable (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) volume 1 (n : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
      exact ⟨hc.1.indicator measurableSet_Ici, hc.2.indicator measurableSet_Ici⟩
    have hnX : IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume (n : ℝ) X := by
      refine ContinuousOn.intervalIntegrable_of_Icc hn_leX ?_
      have hc : ContinuousOn (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) (Set.Icc (n : ℝ) X) := by
        intro s hs
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (lt_of_lt_of_le hn_pos hs.1).ne')).continuousWithinAt
      exact hc.congr fun s hs => Set.indicator_of_mem hs.1 _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1n hnX]
    have hz : ∫ t in (1 : ℝ)..(n : ℝ),
        Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t = 0 := by
      have h_eq : Set.EqOn
          (Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2))
          (fun _ => (0 : ℝ)) (Set.Ioo 1 (n : ℝ)) :=
        fun t ht => Set.indicator_of_notMem (not_le.mpr ht.2) _
      rw [intervalIntegral.integral_of_le hn_ge1, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_eq]
      simp
    have hmain : ∫ t in (n : ℝ)..X,
        Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t =
        ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X) := by
      have hcongr : ∫ t in (n : ℝ)..X,
          Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t =
          ∫ t in (n : ℝ)..X, ArithmeticFunction.vonMangoldt n / t ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hn_leX] at hs
        exact Set.indicator_of_mem hs.1 _
      rw [hcongr]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) X, HasDerivAt (fun s : ℝ => -(1 / s)) ((t ^ 2)⁻¹) t := by
        intro t ht
        have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have h := (hasDerivAt_inv ht_pos.ne').neg
        convert h using 1
        · ext s; simp [one_div]
        · field_simp [ht_pos.ne']
      have hint_inv : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (n : ℝ) X := by
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    rw [hz, zero_add, hmain]
  unfold aRampAlt
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_ind]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hX] at ht
  have hfilter : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ t) = Finset.Icc 1 (Nat.floor t) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hnt⟩; exact ⟨h1, (Nat.le_floor_iff (by linarith [ht.1])).mpr hnt⟩
    · rintro ⟨h1, hnt⟩
      have hnt' : (n : ℝ) ≤ t := (Nat.le_floor_iff (by linarith [ht.1])).mp hnt
      exact ⟨⟨h1, (Nat.le_floor_iff (by linarith)).mpr (hnt'.trans ht.2)⟩, hnt'⟩
  calc ∑ n ∈ Finset.Icc 1 N,
          Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t
      = ∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n / t ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hnt : (n : ℝ) ≤ t <;> simp [hnt]
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ t),
          ArithmeticFunction.vonMangoldt n / t ^ 2 := by rw [Finset.sum_filter]
    _ = ∑ n ∈ Finset.Icc 1 (Nat.floor t), ArithmeticFunction.vonMangoldt n / t ^ 2 := by rw [hfilter]
    _ = psiAlt t / t ^ 2 := by unfold psiAlt; rw [Finset.sum_div]

end ChebyshevRampIndependentChain
"""

SORRY_SOURCE = """import ChebyshevRamp

theorem sorry_control : RH.ChebyshevRamp.A_ramp 3 = 0 := by
  sorry
"""

CONTAMINATION_SOURCE = """import ChebyshevRamp

axiom chebyshevRampArchiveContamination : ∀ X : ℝ, RH.ChebyshevRamp.A_ramp X = 0

theorem contaminated_claim : RH.ChebyshevRamp.A_ramp 3 = 0 :=
  chebyshevRampArchiveContamination 3

#print axioms contaminated_claim
"""

CONSTRUCTION_PROBE = """import ChebyshevRamp
import ConstructionChecks
#print axioms ChebyshevRampARampControls.target_eq_zero_of_le_one
#print axioms ChebyshevRampARampControls.target_at_two_eq_zero
#print axioms ChebyshevRampARampControls.target_at_three
#print axioms ChebyshevRampARampControls.target_nonneg
"""

INDEPENDENT_PROBE = """import IndependentChain
#print axioms ChebyshevRampIndependentChain.independent_aRampAlt_at_three
#print axioms ChebyshevRampIndependentChain.independent_aRampAlt_nonneg
#print axioms ChebyshevRampIndependentChain.independent_ramp_integral_no_target
"""


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def run(command: list[str], cwd: Path, env: dict[str, str], timeout: int = 600) -> subprocess.CompletedProcess:
    return subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True, check=False, timeout=timeout)


def public_text(text: str, build: Path) -> str:
    for path, replacement in ((str(build), "<build>"), (str(REPO), "<repo>"),
                              (str(ROOT), "<portal>"), (str(ROOT.parent), "<workspace>")):
        text = text.replace(path, replacement)
    text = re.sub(r"/[t]mp/[^\s:]+", "<tmp>", text)
    require(not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", text), "private path remained in public log")
    require("\u00ad" not in text and not re.search(r"[\u0400-\u04FF]|[\u3000-\u9FFF\uAC00-\uD7AF]", text),
            "problematic character in public log")
    return text


def parse_axioms(log: str) -> dict[str, list[str]]:
    result = {}
    for match in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S):
        result[match.group(1)] = sorted(x.strip() for x in match.group(2).split(",") if x.strip())
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True)
    parser.add_argument("--discovery", action="store_true")
    args = parser.parse_args()
    out = ROOT / args.out
    require(not out.exists(), "output directory already exists; fresh directory required")
    out.mkdir(parents=True)

    target_inputs = json.loads(TARGET_INPUTS.read_text(encoding="utf-8"))
    control_inputs = json.loads(CONTROL_INPUTS.read_text(encoding="utf-8"))
    require(target_inputs["status"] == "OFFICIAL_FROZEN_AFTER_PRELIMINARY", "target inputs not frozen")
    require(control_inputs["unit"] == UNIT and control_inputs["declaration"] == TARGET, "wrong unit")
    require(control_inputs["sourceCommit"] == target_inputs["sourceCommit"], "source commit mismatch")
    require(control_inputs["targetInputsSha256"] == sha(TARGET_INPUTS), "target inputs hash mismatch")
    require(control_inputs["targetPinSha256"] == sha(PIN), "target pin hash mismatch")
    if not args.discovery:
        require(control_inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2", "control inputs not frozen")
        require(control_inputs["scriptSha256"] == sha(Path(__file__).resolve()), "control script changed")

    source_path = REPO / SOURCE_REL
    require(sha(source_path) == target_inputs["sources"]["ChebyshevRamp"]["sha256"], "source changed")
    original_source = source_path.read_text(encoding="utf-8")
    old_line = control_inputs["brokenTarget"]["originalLine"]
    new_line = control_inputs["brokenTarget"]["mutatedLine"]
    require(original_source.count(old_line) == 1, "broken-target mutation anchor not unique")
    broken_source = original_source.replace(old_line, new_line, 1)

    # Ensure IndependentChain contains zero references to RH.ChebyshevRamp or target module.
    require("ChebyshevRamp" not in INDEPENDENT_SOURCE.replace("ChebyshevRampIndependentChain", ""), "independent chain references ChebyshevRamp")
    require("A_ramp" not in INDEPENDENT_SOURCE and "psi_nat" not in INDEPENDENT_SOURCE and "R_cheb" not in INDEPENDENT_SOURCE,
            "independent chain references target identifiers")

    caches: list[Path] = []
    for name, revision in target_inputs["packageRevisions"].items():
        package = (PACKAGES / name).resolve()
        require(package.is_dir(), f"package missing: {name}")
        actual = subprocess.check_output(["git", "-c", f"safe.directory={package}", "-C", str(package), "rev-parse", "HEAD"], text=True).strip()
        require(actual == revision, f"package revision mismatch: {name}")
        cache = package / ".lake" / "build" / "lib" / "lean"
        if cache.is_dir() and any(cache.rglob("*.olean")):
            caches.append(cache)

    allowed = set(target_inputs["probe"]["allowedAxioms"])
    exit_codes: dict[str, int] = {}

    with tempfile.TemporaryDirectory(prefix="chebyshev-ramp-controls-") as temporary:
        build = Path(temporary)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *caches]))
        env["LEAN_SYSROOT"] = str(LEAN.parent.parent)
        env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")

        # 1. Fresh target compile.
        shutil.copyfile(source_path, build / "ChebyshevRamp.lean")
        comp_target = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", "ChebyshevRamp.olean", "ChebyshevRamp.lean"], build, env)
        exit_codes["targetChebyshevRamp"] = comp_target.returncode
        require(comp_target.returncode == 0 and (build / "ChebyshevRamp.olean").is_file(), "target compile failed")

        # 2. Positive construction checks against target.
        (out / "ConstructionChecks.lean").write_text(CONSTRUCTION_SOURCE, encoding="utf-8")
        (build / "ConstructionChecks.lean").write_text(CONSTRUCTION_SOURCE, encoding="utf-8")
        comp_cons = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", "ConstructionChecks.olean", "ConstructionChecks.lean"], build, env)
        exit_codes["construction"] = comp_cons.returncode
        (out / "construction-compile.log").write_text(public_text(comp_cons.stdout + comp_cons.stderr, build), encoding="utf-8")
        require(comp_cons.returncode == 0 and (build / "ConstructionChecks.olean").is_file(), "construction compile failed")

        (build / "ConstructionProbe.lean").write_text(CONSTRUCTION_PROBE, encoding="utf-8")
        probe_cons = run([str(LEAN), "-DwarningAsError=true", "ConstructionProbe.lean"], build, env)
        exit_codes["constructionProbe"] = probe_cons.returncode
        probe_cons_log = public_text(probe_cons.stdout + probe_cons.stderr, build)
        (out / "construction-probe.log").write_text(probe_cons_log, encoding="utf-8")
        require(probe_cons.returncode == 0, "construction probe failed")
        cons_axioms = parse_axioms(probe_cons_log)
        expected_cons = [
            "ChebyshevRampARampControls.target_eq_zero_of_le_one",
            "ChebyshevRampARampControls.target_at_two_eq_zero",
            "ChebyshevRampARampControls.target_at_three",
            "ChebyshevRampARampControls.target_nonneg",
        ]
        require(all(name in cons_axioms and set(cons_axioms[name]) <= allowed for name in expected_cons), "construction axiom mismatch")

        # 3. Independent chain (Mathlib only, isolated build dir with no ChebyshevRamp.olean).
        indep_dir = build / "indep"
        indep_dir.mkdir()
        indep_env = env.copy()
        indep_env["LEAN_PATH"] = os.pathsep.join(map(str, [indep_dir, *caches]))
        (out / "IndependentChain.lean").write_text(INDEPENDENT_SOURCE, encoding="utf-8")
        (indep_dir / "IndependentChain.lean").write_text(INDEPENDENT_SOURCE, encoding="utf-8")
        comp_indep = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", "IndependentChain.olean", "IndependentChain.lean"], indep_dir, indep_env)
        exit_codes["independent"] = comp_indep.returncode
        (out / "independent-compile.log").write_text(public_text(comp_indep.stdout + comp_indep.stderr, indep_dir), encoding="utf-8")
        require(comp_indep.returncode == 0 and (indep_dir / "IndependentChain.olean").is_file(), "independent chain compile failed")

        (indep_dir / "IndependentProbe.lean").write_text(INDEPENDENT_PROBE, encoding="utf-8")
        probe_indep = run([str(LEAN), "-DwarningAsError=true", "IndependentProbe.lean"], indep_dir, indep_env)
        exit_codes["independentProbe"] = probe_indep.returncode
        probe_indep_log = public_text(probe_indep.stdout + probe_indep.stderr, indep_dir)
        (out / "independent-probe.log").write_text(probe_indep_log, encoding="utf-8")
        require(probe_indep.returncode == 0, "independent probe failed")
        indep_axioms = parse_axioms(probe_indep_log)
        expected_indep = [
            "ChebyshevRampIndependentChain.independent_aRampAlt_at_three",
            "ChebyshevRampIndependentChain.independent_aRampAlt_nonneg",
            "ChebyshevRampIndependentChain.independent_ramp_integral_no_target",
        ]
        require(all(name in indep_axioms and set(indep_axioms[name]) <= allowed for name in expected_indep), "independent axiom mismatch")

        # 4. Negative control: sorryControl.
        (out / "SorryControl.lean").write_text(SORRY_SOURCE, encoding="utf-8")
        (build / "SorryControl.lean").write_text(SORRY_SOURCE, encoding="utf-8")
        comp_sorry = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", "SorryControl.olean", "SorryControl.lean"], build, env)
        exit_codes["sorryControl"] = comp_sorry.returncode
        sorry_log = public_text(comp_sorry.stdout + comp_sorry.stderr, build)
        (out / "sorry-compile.log").write_text(sorry_log, encoding="utf-8")
        sorry_olean = (build / "SorryControl.olean").exists()
        require(comp_sorry.returncode != 0 and not sorry_olean, "sorry control unexpectedly passed")
        for needle in control_inputs["sorryControl"]["requiredSubstrings"]:
            require(needle in sorry_log, f"sorry log missing substring: {needle}")

        # 5. Negative control: brokenTarget (isolated dir, single sign mutation in A_ramp).
        broken_dir = build / "broken"
        broken_dir.mkdir()
        broken_env = env.copy()
        broken_env["LEAN_PATH"] = os.pathsep.join(map(str, [broken_dir, *caches]))
        (broken_dir / "ChebyshevRampBroken.lean").write_text(broken_source, encoding="utf-8")
        comp_broken = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", "ChebyshevRampBroken.olean", "ChebyshevRampBroken.lean"], broken_dir, broken_env)
        exit_codes["brokenTarget"] = comp_broken.returncode
        broken_log = public_text(comp_broken.stdout + comp_broken.stderr, broken_dir)
        (out / "brokenTarget-compile.log").write_text(broken_log, encoding="utf-8")
        broken_olean = (broken_dir / "ChebyshevRampBroken.olean").exists()
        require(comp_broken.returncode != 0 and not broken_olean, "brokenTarget unexpectedly passed")
        for needle in control_inputs["brokenTarget"]["requiredSubstrings"]:
            require(needle in broken_log, f"brokenTarget log missing substring: {needle}")

        # 6. Negative control: contamination axiom injected and rejected by whitelist.
        (out / "Contamination.lean").write_text(CONTAMINATION_SOURCE, encoding="utf-8")
        (build / "Contamination.lean").write_text(CONTAMINATION_SOURCE, encoding="utf-8")
        comp_contam = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", "Contamination.olean", "Contamination.lean"], build, env)
        exit_codes["contamination"] = comp_contam.returncode
        contam_log = public_text(comp_contam.stdout + comp_contam.stderr, build)
        (out / "contamination-compile.log").write_text(contam_log, encoding="utf-8")
        contam_axioms = parse_axioms(contam_log)
        detected = "chebyshevRampArchiveContamination" in contam_axioms.get("contaminated_claim", [])
        whitelist_rejected = any(ax not in allowed for ax in contam_axioms.get("contaminated_claim", []))
        require(comp_contam.returncode == 0 and detected and whitelist_rejected, "contamination control did not detect injected axiom")

    all_axioms = {**cons_axioms, **indep_axioms}
    report = {
        "schemaVersion": 1,
        "unit": UNIT,
        "declaration": TARGET,
        "ok": True,
        "sourceCommit": target_inputs["sourceCommit"],
        "targetPinSha256": sha(PIN),
        "targetInputsSha256": sha(TARGET_INPUTS),
        "inputsSha256": sha(CONTROL_INPUTS),
        "constructionChecks": expected_cons,
        "independentChainChecks": expected_indep,
        "independentChainUsesTarget": False,
        "independentChainIsolatedFromChebyshevRamp": True,
        "constructionCheckAxioms": all_axioms,
        "sorryControl": {"strictCompileRejected": True, "oleanProduced": False,
                         "exitCode": exit_codes["sorryControl"]},
        "brokenTarget": {"strictCompileRejected": True, "oleanProduced": False,
                         "exitCode": exit_codes["brokenTarget"],
                         "mutation": "single sign flip in A_ramp: (1/(n:R) - 1/X) -> (1/(n:R) + 1/X)"},
        "contamination": {"detected": detected, "whitelistRejected": whitelist_rejected,
                          "injectedAxiom": "chebyshevRampArchiveContamination",
                          "observedAxioms": contam_axioms.get("contaminated_claim", [])},
        "exitCodes": exit_codes,
        "artifactSha256": {
            "constructionSource": sha(out / "ConstructionChecks.lean"),
            "constructionCompileLog": sha(out / "construction-compile.log"),
            "constructionProbeLog": sha(out / "construction-probe.log"),
            "independentSource": sha(out / "IndependentChain.lean"),
            "independentCompileLog": sha(out / "independent-compile.log"),
            "independentProbeLog": sha(out / "independent-probe.log"),
            "sorrySource": sha(out / "SorryControl.lean"),
            "sorryCompileLog": sha(out / "sorry-compile.log"),
            "brokenTargetCompileLog": sha(out / "brokenTarget-compile.log"),
            "contaminationSource": sha(out / "Contamination.lean"),
            "contaminationCompileLog": sha(out / "contamination-compile.log"),
        },
    }
    (out / "reproduction.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("CONTROLS_OK", UNIT, "discovery", args.discovery)
    print("OUTPUT", out)
    print("REPORT_SHA256", sha(out / "reproduction.json"))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"CONTROLS_FAILED: {exc}", file=sys.stderr)
        raise SystemExit(1)
