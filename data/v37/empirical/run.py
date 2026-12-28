"""Reproduce the SSZ V37 empirical controls. Download fixed public files on first use."""
import hashlib, json, urllib.request
from pathlib import Path
import numpy as np
from scipy.signal import butter,sosfiltfilt,welch
from scipy.special import ndtr,ndtri
from astropy.io import fits

RAW=Path(__file__).resolve().parent/'raw'
RAW.mkdir(exist_ok=True)
URL='https://gwosc.org/eventapi/json/GWTC-1-confident/GW150914/v3/'
sources={
'H1.txt.gz':(URL+'H-H1_GWOSC_4KHZ_R1-1126259447-32.txt.gz','fefe8717306109460b6c9cff74da6beb9e80ee624824b4b09bdd2c54ce9b4dfc'),
'L1.txt.gz':(URL+'L-L1_GWOSC_4KHZ_R1-1126259447-32.txt.gz','43d30a710d6ed4a8f27d13f45182f3825cbe99f87287b518618c8ff0e25e0d7c'),
'nicer.fits':('https://zenodo.org/records/3524232/files/J0030+0451_merged_phase_0.25-3keV.fits?download=1','d9e4a2b73200d7a49b27f3b51eabe3361d36a4f85ff247262d9c580bd7af507b')}
def get(name):
    path=RAW/name
    url,sha=sources[name]
    if not path.exists():
        with urllib.request.urlopen(url,timeout=90) as r:
            data=r.read()
        if hashlib.sha256(data).hexdigest()!=sha: raise ValueError(name)
        path.write_bytes(data)
    if hashlib.sha256(path.read_bytes()).hexdigest()!=sha: raise ValueError(name)
    return path

def gw():
    fs=4096
    H,L=[np.loadtxt(get(x+'.txt.gz')) for x in ('H1','L1')]
    assert H.shape==L.shape==(32*fs,) and np.isfinite([H,L]).all()
    out={}
    def whiten(x):
        # Exclude GPS 1126259461..1126259464 from both PSD estimates.
        f,psd=welch(np.r_[x[:14*fs],x[17*fs:]],fs,nperseg=fs,noverlap=0,average='median')
        assert np.all(psd>0)
        return np.fft.irfft(np.fft.rfft(x)/np.sqrt(np.interp(np.fft.rfftfreq(len(x),1/fs),f,psd)))
    white=np.array([whiten(H),whiten(L)])
    for mode,lo,hi in [(m,a,b) for m in ['bandpass','whitened'] for a,b in [(35,350),(50,250),(80,300)]]:
        filt=butter(4,[lo,hi],fs=fs,btype='bandpass',output='sos')
        h,l=sosfiltfilt(filt,white if mode=='whitened' else np.array([H,L]),axis=-1)
        def lag(t):
            # H(t+lag) vs L(t). Profile the unknown relative sign and lag in EVERY window.
            i=round(t*fs)
            a=l[i:i+fs//4]
            b=np.lib.stride_tricks.sliding_window_view(h[i-41:i+fs//4+41],len(a))
            a=a-a.mean()
            b=b-b.mean(axis=1,keepdims=True)
            r=b@a/(np.linalg.norm(b,axis=1)*np.linalg.norm(a))
            j=np.argmax(abs(r))
            return float(r[j]),float(1000*(j-41)/fs)
        r,dt=lag(15.2)
        controls=[abs(lag(i/2)[0]) for i in range(4,60) if not 14<=i/2<=17]
        out[f'{mode} {lo}-{hi} Hz']=dict(pearson=r,lag_H_after_L_ms=dt,
            controls=len(controls),median_abs_control=float(np.median(controls)),
            max_abs_control=max(controls),exceedances=sum(c>=abs(r) for c in controls))
    return out

def nicer():
    with fits.open(get('nicer.fits')) as data:
        events=data['EVENTS'].data
        phase=events['PULSE_PHASE']
        pi=events['PI']
        assert np.all((0<=phase)&(phase<1)) and len(phase)==1581519
        out={}
        for lo,hi in [(25,99),(100,300)]:
            p=phase[(lo<=pi)&(pi<=hi)]
            counts=np.histogram(p,bins=32,range=(0,1))[0]
            assert counts.sum()==len(p)
            out[f'PI_{lo}_{hi}']=dict(photons=len(p),counts=counts.tolist(),
                harmonic_modulation=[float(2*abs(np.mean(np.exp(2j*np.pi*k*p)))) for k in (1,2)])
        assert sum(d['photons'] for d in out.values())==len(events)
        return out

def statistical_power():
    # Fixed inputs from grand audit Keck and VLTI rows for the SAME Sgr A* image.
    y=np.array([-.04,-.08])
    sig=np.array([.095,.09])
    u=np.ones(2)
    critical=ndtri(.975)
    records=[]
    for rho in [0,.25,.5,.75,.9,.95]:
        C=np.outer(sig,sig)*np.array([[1,rho],[rho,1]])
        weights=np.linalg.solve(C,u)
        weights/=weights.sum()
        se=np.sqrt(weights@C@weights)
        assert np.isclose(weights.sum(),1)
        powers=[]
        for L,impact in [(0,2*np.e),(1,5.372774433),(2,5.162791729),(2.7124744254,4.876964976),(3,4.700447351)]:
            delta=impact/(3*np.sqrt(3))-1
            z=abs(delta)/se
            power=ndtr(-critical-z)+ndtr(z-critical)
            powers.append(dict(L=L,delta=delta,power=power))
        records.append(dict(rho=rho,GLS_weights=weights.tolist(),estimate=weights@y,
                            sigma=se,conditional_scenarios=powers))
    return records

if __name__=='__main__':
    print(json.dumps(dict(sources=sources,GW150914=gw(),J0030=nicer(),SgrA_sensitivity=statistical_power()),
                     allow_nan=False,indent=2))
