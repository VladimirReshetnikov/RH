"""Synthetic tests; these are not Lean checks or full-repository tests."""
import unittest
from propose_aliases import (A, B, AA, BB, FILES, MARKER, DEFS, OPEN,
                             REPORT_MARKER, REPORT_RE, transform, git_blob)

class AliasTests(unittest.TestCase):
    def test_schedule_patterns(self):
        for name, (_, na, nb) in FILES.items():
            if not name.startswith('Completion/'):
                continue
            s = MARKER + '\n' + (A+'\n')*na + (B+'\n')*nb
            t = transform(name, s)
            self.assertEqual(t.count(AA), na)
            self.assertEqual(t.count(BB), nb)
            self.assertIn(DEFS if name.endswith('Assembly.lean') else OPEN, t)
            with self.assertRaises(ValueError):
                transform(name, s + A)
    def test_report_patterns(self):
        name = next(n for n in FILES if n.startswith('Primes/'))
        multiline = ('(largeRange ⋏ sieveLargeRange) ⟶\n'
                     '      Fm.all (dvd (var 0) reportModulus ⟶\n'
                     '        le (var 0) (isqrt reportCutoff) ⟶ test reportCutoff (var 0))\n')
        single = multiline.replace('⟶\n        le', '⟶ le')
        s = REPORT_MARKER + '\n' + multiline*20 + single
        self.assertEqual(len(list(REPORT_RE.finditer(s))), 21)
        self.assertEqual(transform(name, s).count('reportInputFormula test'), 21)
        with self.assertRaises(ValueError):
            transform(name, s + single)
    def test_blob(self):
        self.assertEqual(git_blob(b'hello\n'), 'ce013625030ba8dba906f756967f9e9ca394464a')

if __name__ == '__main__':
    unittest.main()
