"""Numerical replay and mutation checks. Uses the same SHA-pinned raw cache as run.py."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import numpy as np
import run


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reference = json.loads(Path(__file__).with_name('results.json').read_text())

    def test_hash_mutation(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(run,'RAW',Path(tmp)):
            (Path(tmp)/'H1.txt.gz').write_bytes(b'truncated')
            with self.assertRaises(ValueError):
                run.get('H1.txt.gz')

    def test_gw_replay(self):
        out = run.gw()
        self.assertEqual(len(out), 6)
        for band,row in out.items():
            ref=self.reference['GW150914'][band]
            self.assertEqual(set(row), set(ref))
            for k,v in row.items():
                self.assertAlmostEqual(v, ref[k], places=7)

    def test_profile(self):
        out=run.nicer()
        self.assertEqual(sum(sum(row['counts']) for row in out.values()),1581519)
        for key,row in out.items():
            ref=self.reference['J0030'][key]
            self.assertEqual(ref['counts'],row['counts'])
            np.testing.assert_allclose(ref['harmonic_modulation'],row['harmonic_modulation'])

    def test_gls(self):
        out=run.statistical_power()
        for row in out:
            a,b=.095,.09
            r=row['rho']
            exact_var=(a*b)**2*(1-r*r)/(a*a+b*b-2*r*a*b)
            self.assertAlmostEqual(row['sigma']**2,exact_var)
            self.assertEqual(len(row['conditional_scenarios']),5)
            for s in row['conditional_scenarios']:
                self.assertTrue(.05<=s['power']<=1)
        self.assertGreater(out[0]['conditional_scenarios'][3]['power'],
                           out[-1]['conditional_scenarios'][3]['power'])

if __name__=='__main__':
    unittest.main()
