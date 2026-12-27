import unittest
from scripts.kernel_graph import resolve

class KernelGraphTests(unittest.TestCase):
    def setUp(self):
        self.items = [dict(id=name, fullName='M.'+name, file='M.lean',
                           fullSourceSha256='a'*64, kind='theorem') for name in ['a','b']]
        self.exports = {d['fullName']:dict(module='M', kind='theorem', sourceSha256='a'*64,
                                          typeDeps=[], proofDeps=[], axioms=[]) for d in self.items}
        self.exports['M.a']['proofDeps'] = ['Other.b','b','M.a']

    def edges(self):
        resolve(self.items, self.exports, {})
        return self.items[0]['deps']

    def test_exact_only(self):
        self.assertEqual(self.edges(), [])
        self.exports['M.a']['typeDeps'] = ['M.b','M.b']
        self.assertEqual(self.edges(), ['b'])

    def test_collision(self):
        self.exports['M.a']['proofDeps'] = ['M.b']
        self.items.append(dict(self.items[1],id='other'))
        self.assertEqual(self.edges(), [])

    def test_drift(self):
        self.exports['M.a']['proofDeps'] = ['M.b']
        for field in ('module','kind','sourceSha256'):
            original = self.exports['M.b'][field]
            self.exports['M.b'][field] = 'invalid'
            self.assertEqual(self.edges(), [])
            self.exports['M.b'][field] = original
