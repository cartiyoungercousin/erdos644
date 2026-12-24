"""usage: python3 fastrun.py [/path/to/]runX.py args...   (run from, or point to, the engine directory)
Env: LP=dlp compiled dual simplex (dlp.cpp; run7/Solver7 only; changes the tree; closures still certified exactly); VERIFY=1 cross-checks each certificate;
KB=n branching width (changes the tree); SCORE=sum|max|mix|prod branch rule (changes the tree, see branchv.py); PRICING=devex (changes the tree); NOSPEED=1 runs the unpatched engine;
MAXNODES=n stops the search after n nodes (for comparisons; the run is then reported as 'time' survivor)."""
import sys, os, time, runpy
os.environ.setdefault('OMP_NUM_THREADS', '1')
here = os.path.dirname(os.path.abspath(__file__))
script = os.path.abspath(sys.argv[1]); sys.argv = sys.argv[1:]
sys.path.insert(0, os.path.dirname(script)); sys.path.append(here)
if os.environ.get('PRICING') == 'devex':
    import highspy
    class H(highspy.Highs):
        def __init__(s):
            super().__init__(); s.setOptionValue('simplex_dual_edge_weight_strategy', 1)
    highspy.Highs = H
import eng, eng5
if not os.environ.get('NOSPEED'):
    import speedup
    speedup.apply()
if os.environ.get('LP') == 'dlp':
    import dlp
    dlp.apply()
if os.environ.get('NOSCAN'): eng5.Solver5.scan = lambda s, st, p: []      # no MILP cover discovery (for control runs)
if os.environ.get('SCORE'):
    import branchv
    branchv.apply()
MN = int(os.environ.get('MAXNODES', '0'))
if MN:
    r0 = eng5.Solver5.rec
    def rec(s, st, depth):
        if s.nodes >= MN: s.surv = ('time', st, s.lp.pt()); raise eng.Survivor
        return r0(s, st, depth)
    eng5.Solver5.rec = rec
T0 = time.time()
try:
    runpy.run_path(script, run_name='__main__')
finally:
    if os.environ.get('LP') == 'dlp': print('dlp highs-fallbacks', dlp.STATS['fallback'], file=sys.stderr)
    print('wall %.2f' % (time.time() - T0), file=sys.stderr)
