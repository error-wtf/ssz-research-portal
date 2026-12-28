# V37 empirical controls • Carmen Casu and Lino Casu

These controls test data processing and conditional sensitivity. There is no SSZ gravitational waveform, neutron-star emission model or visibility likelihood here. None of these diagnostics distinguishes the theories by itself.

## Reproduce

Tested on Python 3.12. Install the three pinned packages in an isolated environment, then run in this folder.

    python -m pip install -r requirements.txt
    python run.py > replay.json
    python -m unittest -v test_controls

The first run downloads about 77 MB into raw/. URLs and expected SHA-256 values are in run.py and results.json. Every use verifies the local file. No account or credentials are required.

## GW150914 • strain, not parameter posterior

[GWOSC GW150914-v3](https://gwosc.org/api/v2/event-versions/GW150914-v3/strain-files) provides 32 seconds each of H1 and L1 strain at 4096 Hz starting GPS 1126259447. The test scans ±41 samples of H1 relative to L1 and maximizes absolute Pearson correlation over 0.25 s starting GPS 1126259462.2, rounded to the nearest sample. All 49 comparison windows use the same search. Their starts are 0.5 s apart and exclude seconds 14 through 17 relative to the file start.

For each detector, the whitening spectrum uses the median of 29 non-overlapping one-second periodograms outside [14,17) s. A fourth-order Butterworth bandpass is applied forward and backward. In all three whitened bands H1 follows L1 by 30 samples (7.324 ms). At 35–350 Hz the correlation is −0.648 and none of the 49 controls exceeds its magnitude. With the bandpass alone 31 of 49 exceed the event statistic. The additional whitening comparison was introduced after observing the poor bandpass-only controls. Filter selection, shared noise estimation and a known event time preclude interpreting those counts as a discovery significance or a propagation-speed measurement.

## NICER • PSR J0030+0451

[Bogdanov et al., Zenodo 3524232](https://doi.org/10.5281/zenodo.3524232) provide cleaned, already phase-tagged NICER events. This public deposit is distinct from a new reduction of HEASARC telemetry. The archive MD5 is 463bbac7203bb45bb02ea0deed49f083. PI channels 25–99 and 100–300 contain 975,569 and 605,950 photons respectively. The 32-bin profiles include background. The first and second Fourier amplitudes, twice the magnitude of the sample mean of exp(2πik phase), are (0.09224, 0.21117) and (0.04732, 0.09044). Background, instrumental response, exposure, timing model and spot geometry must enter any physical likelihood.

## Sgr A* • prospective sensitivity

The [EHT shadow analysis](https://doi.org/10.3847/2041-8213/ac6756) supplies two reductions of one image with alternative mass priors. We reuse the Grand Audit summaries (Keck −0.04 ± 0.095, VLTI −0.08 ± 0.09, symmetrized). These are calibration-dependent summaries, not raw visibility data. The correlation is unknown. A Gaussian common-mean GLS sensitivity calculation assumes C₁₂ = ρσ₁σ₂, w = C⁻¹1/(1ᵀC⁻¹1) and standard error √(wᵀCw). The zero-correlation case is an optimistic sensitivity limit. No pooled estimate is recommended without the joint likelihood.

For each of five precomputed [V36 scenarios](https://github.com/error-wtf/beweise/blob/1b0bd144de45efa8c18fe7ce197d083f594026b4/docs/ssz-v36/mass.csv), the idealized shift is (impact/μ)/(3√3) − 1. No observed delta selects a scenario. The two-sided 5% Gaussian test integrates both tails at that shift. For the critical branch the power ranges from 15.58% at ρ=0 down to 10.48% at ρ=0.95. L is fixed within a scenario. A universal length requires L=ℓc²/(GM) across sources. Neither spin nor radiative transfer is modeled. No empirical preference for SSZ or GR follows.
