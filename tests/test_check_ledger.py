"""Negative controls for tools/check_ledger.py: each planted corruption must make it exit non-zero. Run from repo root: python3 -m unittest discover -s tests"""
import csv, os, shutil, subprocess, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def run_in(tmp):
    return subprocess.run([sys.executable, os.path.join(ROOT, 'tools', 'check_ledger.py')], cwd=tmp, capture_output=True, text=True).returncode
class T(unittest.TestCase):
    def mk(self):
        d = tempfile.mkdtemp(dir=ROOT); os.makedirs(d + '/data'); shutil.copytree(ROOT + '/data/engine_logs', d + '/data/engine_logs'); shutil.copy(ROOT + '/data/fon10_per_modulus.csv', d + '/data/'); self.addCleanup(lambda: shutil.rmtree(d)); return d
    def test_clean(self): self.assertEqual(run_in(self.mk()), 0)
    def _mut(self, f):
        d = self.mk(); p = d + '/data/fon10_per_modulus.csv'; rows = list(csv.DictReader(open(p))); f(rows, d)
        w = csv.DictWriter(open(p, 'w', newline=''), fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows); return run_in(d)
    def test_gap(self): self.assertNotEqual(self._mut(lambda r, d: r.pop(10)), 0)
    def test_node_count(self): self.assertNotEqual(self._mut(lambda r, d: r[5].__setitem__('nodes', str(int(r[5]['nodes']) + 1))), 0)
    def test_status_hit(self): self.assertNotEqual(self._mut(lambda r, d: r[3].__setitem__('status', 'HIT')), 0)
    def test_log_tamper(self):
        def f(r, d):
            p = d + '/data/engine_logs/fon10_N0600.log'; open(p, 'a').write(' ')
        self.assertNotEqual(self._mut(f), 0)
if __name__ == '__main__': unittest.main()
