# Copyright 2026 Romain Kocupyr.
# SPDX-License-Identifier: Apache-2.0
"""Synthetic survival only. No human observations. Fixed strata and entry rule."""
from random import Random
from conformal_survival import F, km_left, pilot_ratio, choose_lower

ALPHA, DELTA = F(1,5), F(1,50)
LEVELS = [4, 7, 10, 13, 16]
SEED = 193
N = 10000
# Strata 0 and 1 are accepted. Stratum 2 is referred.
G = [32, 90, 60]
CDF = [[22,33,51,70,100],[2,5,12,24,100],[3,6,12,25,100]]


def generate(rng, z):
    u = rng.randrange(100)
    t = next(v for v,b in zip(LEVELS,CDF[z]) if u < b)
    c = 20 if rng.randrange(100) < G[z] else 1
    return min(t,c),int(t<=c),t


def run():
    rng = Random(SEED)
    pilot = [[generate(rng,z)[:2] for _ in range(50000)] for z in range(2)]
    h = [km_left(group, 16) for group in pilot]
    counts = [(sum(d for _,d in group),len(group)) for group in pilot]
    q = pilot_ratio(counts,DELTA)
    calibration, test = [], []
    for group in (calibration,test):
        for _ in range(N):
            z = rng.randrange(3)
            y,d,t = generate(rng,z)
            if z != 2:
                group.append((y,d,h[z]) if group is calibration else (t,d))
    print("SYNTHETIC ONLY",SEED,"n per split",N,"alpha",ALPHA,"delta",DELTA)
    print("KM",h,"q",q,"calibration accepted",len(calibration),
          "test accepted",len(test),"test censored among accepted",sum(1-d for _,d in test))
    for method, ratio, delta, floor in [
        ("naive",1,0,None),("plug-in",1,0,min(h)),("SafeSurv-SCRC",q,DELTA,min(h))]:
        b = choose_lower(calibration,LEVELS,ALPHA,ratio,delta,floor) if min(h)>0 else 0
        exact = sum(F(CDF[z][LEVELS.index(b)-1],200) for z in range(2)) if b>4 else F(0)
        print(method,"lower",b,"test risk",sum(t<b for t,_ in test)/len(test),
              "population risk given fitted bound",exact)


if __name__ == "__main__":
    run()
