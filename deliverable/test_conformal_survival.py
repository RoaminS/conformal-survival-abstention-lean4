# Copyright 2026 Romain Kocupyr.
# SPDX-License-Identifier: Apache-2.0
"""Run with python3 -B deliverable/test_conformal_survival.py."""
import unittest
from itertools import product
from conformal_survival import (F, mean, step, calibrator, selective, safe_bound,
    audit_ipcw, km_left, pilot_ratio, choose_lower, anytime)

a = F(1, 5)
g = F(1, 6)
rows = [(F(1,40),0,1,1,4,10,g,a), (F(3,40),0,1,1,4,1,g,a),
        (F(2,40),0,1,1,4,2,g,a), (F(2,40),1,1,0,2,10,1,1),
        (F(12,40),2,1,0,9,10,1,1), (F(20,40),3,0,0,9,10,1,1)]
grid = [a, F(1,2), F(1)]
tree = (1, False, [(a,(5,True,[(1,(0,False,[]))])),(1-a,(0,False,[]))])


class Tests(unittest.TestCase):
    def test_bias(self):
        for i,j in product(range(1,20),repeat=2):
            b,p = F(i,20),F(j,20)
            t = min(b,p)
            w = [t,p-t,b-t,1-max(b,p)]
            self.assertEqual(mean(w,[1,0,1,0]), b)
            self.assertEqual(mean(w,[1,0,0,0])/p,min(1,b/p))

    def test_grid(self):
        for f in product(range(6),repeat=3):
            if f[0]>=f[1]>=f[2] and mean([a,F(3,10),F(1,2)],f)<=1:
                for b in (a,F(1,2)):
                    t = calibrator(grid,f,b,[0,a,1-a])
                    self.assertLessEqual(t,b)
                    self.assertEqual([u>t for u in grid],[b*x<1 for x in f])
                    self.assertEqual(t==b,list(f)==[step(u,b) for u in grid])

    def test_joint(self):
        self.assertEqual(audit_ipcw(rows,g,1-a,0,latent=True),
                         (F(3,10),F(1,4),F(5,16)))
        safe = [(w,z,s,int(t<3),t,c,x,h) for w,z,s,l,t,c,x,h in rows]
        self.assertEqual(audit_ipcw(safe,g,1-a,0), (a/2,a/2,F(1,8)))
        self.assertEqual(selective([r[0] for r in safe],[r[2] for r in safe],
                                   [r[3] for r in safe],[5*r[3] for r in safe],a),a/2)
        self.assertEqual(anytime(tree,a),(1,a))

    def test_dependence(self):
        data = [(a,0,1,1,3,4,a,1),(1-a,0,1,1,3,1,a,a)]
        truth, plugin, ub = audit_ipcw(data,a,1,a)
        self.assertGreater(truth,plugin+a)
        self.assertLessEqual(truth,ub)
        self.assertEqual(safe_bound(a,1,a,a,latent=True),2*a)

    def test_pilot(self):
        self.assertEqual(km_left([(1,1),(1,0),(3,1)],2),F(1,2))
        self.assertEqual(km_left([(1,1),(1,0),(3,1)],1),1)
        self.assertTrue(0<pilot_ratio([(500,1000)],a)<1)
        self.assertEqual(choose_lower([], [2], a),0)
        self.assertEqual(choose_lower([(2,1,1)]*10,[2,3],a,1,0,1),2)

    def test_mutations(self):
        def change(i,x):
            r = list(rows[0])
            r[i]=x
            return audit_ipcw([tuple(r)]+rows[1:],g,1-a,0)
        cases = [
            lambda: mean([a,a],[0,1]), lambda: mean([-1,2],[0,1]),
            lambda: calibrator(grid,[5,1,0],a), lambda: calibrator(grid,[1,2,0],a),
            lambda: calibrator(grid,[1,0,-1],a), lambda: calibrator(grid,[1,0,0],a,[1,0,0]),
            lambda: calibrator([a,a,1],[1,1,0],a), lambda: step(a,0),
            lambda: selective([1],[0],[0],[1],a),lambda: selective([1],[1],[1],[1],a),
            lambda: selective([1],[1],[0],[2],a),lambda: change(2,0),
            lambda: change(3,2),lambda: change(4,11),lambda: change(5,0),
            lambda: change(6,0),lambda: change(7,0),lambda: change(7,1),
            lambda: safe_bound(a,0,a,a),lambda: safe_bound(a,1,-1,a),
            lambda: anytime((2,False,[]),a),lambda: anytime((1,False,[(1,(2,True,[]))]),a),
            lambda: anytime((1,False,[(a,(1,True,[]))]),a),lambda: anytime((-1,True,[]),a),
            lambda: choose_lower([(2,1,a)],[2],a,1,0,1),
            lambda: pilot_ratio([(10,9)],a),
            lambda: audit_ipcw([(a,0,1,1,3,4,a,1),(1-a,0,1,1,3,1,a,a)],a,1,a,latent=True)]
        for i,fn in enumerate(cases):
            with self.subTest(case=i), self.assertRaises(ValueError):
                fn()
        print(len(cases),"mutations tested")


if __name__ == "__main__":
    unittest.main(verbosity=2)
