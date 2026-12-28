# V37 verification note · finite vacuum branches

The SSZ research programme is due to Carmen Casu and Lino Casu. This computational check uses [beweise at 876028e](https://github.com/error-wtf/beweise/tree/876028ece61033e28f73b5f18f695cf43e0590d1/docs/ssz-v36). The independently computed enclosures and the Lean replay address different questions.

## What was enclosed?

For positive normalised inverse radius w in [0, 3/2], the V36 exterior problem starts at y(0)=0, p(0)=1. With A=L² exp(2y) w⁴, differentiate P=p+2Ap³ and substitute P′=−Ap⁴, y′=−p. This gives a regular vector field at w=0,

    p′ = L² exp(2y) w³ p³ (3wp−8) / (1+6Ap²),    y′ = −p.

The denominator is positive on the real domain. Thus the vector field is smooth and solutions are locally unique. The calculation propagates the actual solution for nine nonzero, explicitly specified values of L. The tenth case L=0 has exact solution y=−w and p=1. Its first marginal radius occurs at w=(3−√5)/4, and the light ring at w=1/2.

1. Input strings go through exact rational numbers into 160-bit Arb balls, without binary floating point conversion. Each of 384 steps has length h=1/256. Starting with an enclosed endpoint B, form a tube T by inflating the y and p components by 2h and 4h. On each step require positive p on T and strict inclusion B+[0,h]f([w,w+h],T) inside T in each component. A first exit contradicts the integral equation. Smoothness on this compact tube allows continuation to the endpoint.
2. Compute interval Taylor coefficients by substituting the current polynomials in the vector field, taking coefficient j and dividing by j+1. Retain orders zero through nine from B. Obtain the tenth coefficient from the entire tube, including the full time interval. Taylor's theorem bounds the remainder by that coefficient interval times the tenth power of the elapsed time. Interval Horner evaluation encloses every intermediate state as well as the next endpoint.
3. For each event, use the whole step to exclude zero, otherwise certify a strict derivative sign on the step before testing endpoint signs. The two event functions are q−1/2 and −S, where q=wp, t=Ap², F=(1+t(3q−2))/(1+6t), S=2(1−q)(1−2q)−F. Bisection retains a sign bracket and uses only certified decisions. At the first marginal event require 0<q<1/2. At the first light event require F>0.
4. Results in [validated_family.json](validated_family.json) use Arb midpoint and absolute radius notation. A null means that zero was excluded on every step through w=3/2. Once an event is located, later events of the same kind are not counted. A marginal event alone does not establish a global ISCO.

At the **decimal input 2.7124744254**, the light radius divided by μ lies within 2.36788491387 ± 0.00000000000644. The marginal radius divided by μ lies within 5.8951112851 ± 0.0000000000452. At L=4 the light event is absent on this interval, while a marginal event exists. At L=5 and L=10 both events are absent on the interval. These are statements about fixed inputs and finite intervals. They do not determine the critical parameter of the V33 asymptotic boundary problem or prove the existence of a physical source. The V36 CSV rounds its parameter label to 2.712474425, whereas its generator uses 2.7124744254. The enclosure uses the latter exact decimal.

## Reproduction

Use an independent checkout of the source above as BEWEISE. From this directory run

    python3 -m venv .venv
    .venv/bin/python -m pip install python-flint==0.9.0
    .venv/bin/python validated_family.py
    .venv/bin/python check_family.py "$BEWEISE/docs/ssz-v36/mass.csv"

The producer reads no comparison table. The separate check requires absolute discrepancies below 10⁻⁹ versus the displayed V36 numbers, rejects three mutations, and compares all nine nonzero runs with order nine and h=1/512. The tighter mesh is a consistency check. The enclosure argument relies on inclusion arithmetic and the step tests. The calculation trusts python-flint and Arb. It is not a Lean formalisation of the interval algorithm.

## Independent kernel checks

[Replay log](replay.log) shows compiler, source and binary hashes, with machine-specific directory prefixes removed. Starting from a clean temporary directory, all six Lean modules built under Lean 4.35.0-rc4 with warnings treated as errors and passed leanchecker. Of 43 public declarations in the five kernel files, 34 are theorems (4, 8, 5, 11, 6 in revision order). Both Nanoda binaries accepted the same proof export and returned exactly those 34 names under a hard allowlist of Classical.choice, Quot.sound and propext. This checks the actual statements with their assumptions. No physical or numerical claims beyond those statements follow from the replay.

Put the pinned Lean, leanchecker, leanexport and nanoda_bin on PATH. Set PACKAGES to the parent directory of the matching built Mathlib and auxiliary packages. SECOND_NANODA denotes a separate release build of ammkrn/nanoda_lib at 7aa17cf6d5aca6a298db935f5a317076db2d1e25.

    bash replay.sh "$BEWEISE" "$PACKAGES" "$SECOND_NANODA"
