"""Exact one-sided 17-part recipe. All positions and thresholds are checked at replay."""
ROW=[17, [[0, 14, 15, 16], [[1, 81, 800], [3, 35, 384], [12, 16, 55], [5, 8, 15]], 362880, 1736458], [158863515, 243129600, 8709120, 409, 670, 566, 3246, 1, 4], 131072, [3, 321, 607, 4, [8244976, [32, 59049, 78125, 117649, 161051]]], [3403814400, 1440, 210, 1, -257, 83521], 4, 13, 1, [[1, 11, 3, 6], [1, 4, 12, 9]], 1, [[3, 3]]]
if __name__=="__main__":
 import sys
 from a392684_asymmetric_check import run
 run([ROW],range(17,18),"--literal" in sys.argv)
