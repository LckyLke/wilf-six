module

public import Wilf.Six.Sumset.Scan

/-! Each declaration checks a slice small enough for kernel reduction. -/

@[expose] public section
namespace Wilf.Six.Sumset

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

private theorem m41a2 : checkFirst 41 1 2 = true := by decide +kernel
private theorem m41a3 : checkFirst 41 1 3 = true := by decide +kernel
private theorem m41a4 : checkFirst 41 1 4 = true := by decide +kernel
private theorem m41a5 : checkFirst 41 1 5 = true := by decide +kernel
private theorem m41a6 : checkFirst 41 1 6 = true := by decide +kernel
private theorem m41a7 : checkFirst 41 1 7 = true := by decide +kernel
private theorem m41a8 : checkFirst 41 1 8 = true := by decide +kernel
private theorem m41a9 : checkFirst 41 1 9 = true := by decide +kernel
private theorem m41a10 : checkFirst 41 1 10 = true := by decide +kernel
private theorem m41a11 : checkFirst 41 1 11 = true := by decide +kernel
private theorem m41a12 : checkFirst 41 1 12 = true := by decide +kernel
private theorem m41a13 : checkFirst 41 1 13 = true := by decide +kernel
private theorem m41a14 : checkFirst 41 1 14 = true := by decide +kernel
private theorem m41a15 : checkFirst 41 1 15 = true := by decide +kernel
private theorem m41a16 : checkFirst 41 1 16 = true := by decide +kernel
private theorem m41a17 : checkFirst 41 1 17 = true := by decide +kernel
private theorem m41a18 : checkFirst 41 1 18 = true := by decide +kernel
private theorem m41a19 : checkFirst 41 1 19 = true := by decide +kernel
private theorem m41a20 : checkFirst 41 1 20 = true := by decide +kernel
private theorem m41a21 : checkFirst 41 1 21 = true := by decide +kernel
private theorem m41a22 : checkFirst 41 1 22 = true := by decide +kernel
private theorem m41a23 : checkFirst 41 1 23 = true := by decide +kernel
private theorem m41a24 : checkFirst 41 1 24 = true := by decide +kernel
private theorem m41a25 : checkFirst 41 1 25 = true := by decide +kernel
private theorem m41a26 : checkFirst 41 1 26 = true := by decide +kernel
private theorem m41a27 : checkFirst 41 1 27 = true := by decide +kernel
private theorem m41a28 : checkFirst 41 1 28 = true := by decide +kernel
private theorem m41a29 : checkFirst 41 1 29 = true := by decide +kernel
private theorem m41a30 : checkFirst 41 1 30 = true := by decide +kernel
private theorem m41a31 : checkFirst 41 1 31 = true := by decide +kernel
private theorem m41a32 : checkFirst 41 1 32 = true := by decide +kernel
private theorem m41a33 : checkFirst 41 1 33 = true := by decide +kernel
private theorem m41a34 : checkFirst 41 1 34 = true := by decide +kernel
private theorem m41a35 : checkFirst 41 1 35 = true := by decide +kernel
private theorem m41a36 : checkFirst 41 1 36 = true := by decide +kernel
private theorem m41a37 : checkFirst 41 1 37 = true := by decide +kernel
private theorem m41a38 : checkFirst 41 1 38 = true := by decide +kernel
private theorem m41a39 : checkFirst 41 1 39 = true := by decide +kernel
private theorem m41a40 : checkFirst 41 1 40 = true := by decide +kernel

private theorem m41rest : other 41 = true := by decide +kernel

theorem m41 : tested 41 = true := by
  refine combine ?_ m41rest
  refine step (a := 38) m41a40 ?_
  refine step (a := 37) m41a39 ?_
  refine step (a := 36) m41a38 ?_
  refine step (a := 35) m41a37 ?_
  refine step (a := 34) m41a36 ?_
  refine step (a := 33) m41a35 ?_
  refine step (a := 32) m41a34 ?_
  refine step (a := 31) m41a33 ?_
  refine step (a := 30) m41a32 ?_
  refine step (a := 29) m41a31 ?_
  refine step (a := 28) m41a30 ?_
  refine step (a := 27) m41a29 ?_
  refine step (a := 26) m41a28 ?_
  refine step (a := 25) m41a27 ?_
  refine step (a := 24) m41a26 ?_
  refine step (a := 23) m41a25 ?_
  refine step (a := 22) m41a24 ?_
  refine step (a := 21) m41a23 ?_
  refine step (a := 20) m41a22 ?_
  refine step (a := 19) m41a21 ?_
  refine step (a := 18) m41a20 ?_
  refine step (a := 17) m41a19 ?_
  refine step (a := 16) m41a18 ?_
  refine step (a := 15) m41a17 ?_
  refine step (a := 14) m41a16 ?_
  refine step (a := 13) m41a15 ?_
  refine step (a := 12) m41a14 ?_
  refine step (a := 11) m41a13 ?_
  refine step (a := 10) m41a12 ?_
  refine step (a := 9) m41a11 ?_
  refine step (a := 8) m41a10 ?_
  refine step (a := 7) m41a9 ?_
  refine step (a := 6) m41a8 ?_
  refine step (a := 5) m41a7 ?_
  refine step (a := 4) m41a6 ?_
  refine step (a := 3) m41a5 ?_
  refine step (a := 2) m41a4 ?_
  refine step (a := 1) m41a3 ?_
  refine step (a := 0) m41a2 ?_
  rfl

private theorem m42a2 : checkFirst 42 1 2 = true := by decide +kernel
private theorem m42a3 : checkFirst 42 1 3 = true := by decide +kernel
private theorem m42a4 : checkFirst 42 1 4 = true := by decide +kernel
private theorem m42a5 : checkFirst 42 1 5 = true := by decide +kernel
private theorem m42a6 : checkFirst 42 1 6 = true := by decide +kernel
private theorem m42a7 : checkFirst 42 1 7 = true := by decide +kernel
private theorem m42a8 : checkFirst 42 1 8 = true := by decide +kernel
private theorem m42a9 : checkFirst 42 1 9 = true := by decide +kernel
private theorem m42a10 : checkFirst 42 1 10 = true := by decide +kernel
private theorem m42a11 : checkFirst 42 1 11 = true := by decide +kernel
private theorem m42a12 : checkFirst 42 1 12 = true := by decide +kernel
private theorem m42a13 : checkFirst 42 1 13 = true := by decide +kernel
private theorem m42a14 : checkFirst 42 1 14 = true := by decide +kernel
private theorem m42a15 : checkFirst 42 1 15 = true := by decide +kernel
private theorem m42a16 : checkFirst 42 1 16 = true := by decide +kernel
private theorem m42a17 : checkFirst 42 1 17 = true := by decide +kernel
private theorem m42a18 : checkFirst 42 1 18 = true := by decide +kernel
private theorem m42a19 : checkFirst 42 1 19 = true := by decide +kernel
private theorem m42a20 : checkFirst 42 1 20 = true := by decide +kernel
private theorem m42a21 : checkFirst 42 1 21 = true := by decide +kernel
private theorem m42a22 : checkFirst 42 1 22 = true := by decide +kernel
private theorem m42a23 : checkFirst 42 1 23 = true := by decide +kernel
private theorem m42a24 : checkFirst 42 1 24 = true := by decide +kernel
private theorem m42a25 : checkFirst 42 1 25 = true := by decide +kernel
private theorem m42a26 : checkFirst 42 1 26 = true := by decide +kernel
private theorem m42a27 : checkFirst 42 1 27 = true := by decide +kernel
private theorem m42a28 : checkFirst 42 1 28 = true := by decide +kernel
private theorem m42a29 : checkFirst 42 1 29 = true := by decide +kernel
private theorem m42a30 : checkFirst 42 1 30 = true := by decide +kernel
private theorem m42a31 : checkFirst 42 1 31 = true := by decide +kernel
private theorem m42a32 : checkFirst 42 1 32 = true := by decide +kernel
private theorem m42a33 : checkFirst 42 1 33 = true := by decide +kernel
private theorem m42a34 : checkFirst 42 1 34 = true := by decide +kernel
private theorem m42a35 : checkFirst 42 1 35 = true := by decide +kernel
private theorem m42a36 : checkFirst 42 1 36 = true := by decide +kernel
private theorem m42a37 : checkFirst 42 1 37 = true := by decide +kernel
private theorem m42a38 : checkFirst 42 1 38 = true := by decide +kernel
private theorem m42a39 : checkFirst 42 1 39 = true := by decide +kernel
private theorem m42a40 : checkFirst 42 1 40 = true := by decide +kernel
private theorem m42a41 : checkFirst 42 1 41 = true := by decide +kernel

private theorem m42rest : other 42 = true := by decide +kernel

theorem m42 : tested 42 = true := by
  refine combine ?_ m42rest
  refine step (a := 39) m42a41 ?_
  refine step (a := 38) m42a40 ?_
  refine step (a := 37) m42a39 ?_
  refine step (a := 36) m42a38 ?_
  refine step (a := 35) m42a37 ?_
  refine step (a := 34) m42a36 ?_
  refine step (a := 33) m42a35 ?_
  refine step (a := 32) m42a34 ?_
  refine step (a := 31) m42a33 ?_
  refine step (a := 30) m42a32 ?_
  refine step (a := 29) m42a31 ?_
  refine step (a := 28) m42a30 ?_
  refine step (a := 27) m42a29 ?_
  refine step (a := 26) m42a28 ?_
  refine step (a := 25) m42a27 ?_
  refine step (a := 24) m42a26 ?_
  refine step (a := 23) m42a25 ?_
  refine step (a := 22) m42a24 ?_
  refine step (a := 21) m42a23 ?_
  refine step (a := 20) m42a22 ?_
  refine step (a := 19) m42a21 ?_
  refine step (a := 18) m42a20 ?_
  refine step (a := 17) m42a19 ?_
  refine step (a := 16) m42a18 ?_
  refine step (a := 15) m42a17 ?_
  refine step (a := 14) m42a16 ?_
  refine step (a := 13) m42a15 ?_
  refine step (a := 12) m42a14 ?_
  refine step (a := 11) m42a13 ?_
  refine step (a := 10) m42a12 ?_
  refine step (a := 9) m42a11 ?_
  refine step (a := 8) m42a10 ?_
  refine step (a := 7) m42a9 ?_
  refine step (a := 6) m42a8 ?_
  refine step (a := 5) m42a7 ?_
  refine step (a := 4) m42a6 ?_
  refine step (a := 3) m42a5 ?_
  refine step (a := 2) m42a4 ?_
  refine step (a := 1) m42a3 ?_
  refine step (a := 0) m42a2 ?_
  rfl

private theorem m43a2 : checkFirst 43 1 2 = true := by decide +kernel
private theorem m43a3 : checkFirst 43 1 3 = true := by decide +kernel
private theorem m43a4 : checkFirst 43 1 4 = true := by decide +kernel
private theorem m43a5 : checkFirst 43 1 5 = true := by decide +kernel
private theorem m43a6 : checkFirst 43 1 6 = true := by decide +kernel
private theorem m43a7 : checkFirst 43 1 7 = true := by decide +kernel
private theorem m43a8 : checkFirst 43 1 8 = true := by decide +kernel
private theorem m43a9 : checkFirst 43 1 9 = true := by decide +kernel
private theorem m43a10 : checkFirst 43 1 10 = true := by decide +kernel
private theorem m43a11 : checkFirst 43 1 11 = true := by decide +kernel
private theorem m43a12 : checkFirst 43 1 12 = true := by decide +kernel
private theorem m43a13 : checkFirst 43 1 13 = true := by decide +kernel
private theorem m43a14 : checkFirst 43 1 14 = true := by decide +kernel
private theorem m43a15 : checkFirst 43 1 15 = true := by decide +kernel
private theorem m43a16 : checkFirst 43 1 16 = true := by decide +kernel
private theorem m43a17 : checkFirst 43 1 17 = true := by decide +kernel
private theorem m43a18 : checkFirst 43 1 18 = true := by decide +kernel
private theorem m43a19 : checkFirst 43 1 19 = true := by decide +kernel
private theorem m43a20 : checkFirst 43 1 20 = true := by decide +kernel
private theorem m43a21 : checkFirst 43 1 21 = true := by decide +kernel
private theorem m43a22 : checkFirst 43 1 22 = true := by decide +kernel
private theorem m43a23 : checkFirst 43 1 23 = true := by decide +kernel
private theorem m43a24 : checkFirst 43 1 24 = true := by decide +kernel
private theorem m43a25 : checkFirst 43 1 25 = true := by decide +kernel
private theorem m43a26 : checkFirst 43 1 26 = true := by decide +kernel
private theorem m43a27 : checkFirst 43 1 27 = true := by decide +kernel
private theorem m43a28 : checkFirst 43 1 28 = true := by decide +kernel
private theorem m43a29 : checkFirst 43 1 29 = true := by decide +kernel
private theorem m43a30 : checkFirst 43 1 30 = true := by decide +kernel
private theorem m43a31 : checkFirst 43 1 31 = true := by decide +kernel
private theorem m43a32 : checkFirst 43 1 32 = true := by decide +kernel
private theorem m43a33 : checkFirst 43 1 33 = true := by decide +kernel
private theorem m43a34 : checkFirst 43 1 34 = true := by decide +kernel
private theorem m43a35 : checkFirst 43 1 35 = true := by decide +kernel
private theorem m43a36 : checkFirst 43 1 36 = true := by decide +kernel
private theorem m43a37 : checkFirst 43 1 37 = true := by decide +kernel
private theorem m43a38 : checkFirst 43 1 38 = true := by decide +kernel
private theorem m43a39 : checkFirst 43 1 39 = true := by decide +kernel
private theorem m43a40 : checkFirst 43 1 40 = true := by decide +kernel
private theorem m43a41 : checkFirst 43 1 41 = true := by decide +kernel
private theorem m43a42 : checkFirst 43 1 42 = true := by decide +kernel

private theorem m43rest : other 43 = true := by decide +kernel

theorem m43 : tested 43 = true := by
  refine combine ?_ m43rest
  refine step (a := 40) m43a42 ?_
  refine step (a := 39) m43a41 ?_
  refine step (a := 38) m43a40 ?_
  refine step (a := 37) m43a39 ?_
  refine step (a := 36) m43a38 ?_
  refine step (a := 35) m43a37 ?_
  refine step (a := 34) m43a36 ?_
  refine step (a := 33) m43a35 ?_
  refine step (a := 32) m43a34 ?_
  refine step (a := 31) m43a33 ?_
  refine step (a := 30) m43a32 ?_
  refine step (a := 29) m43a31 ?_
  refine step (a := 28) m43a30 ?_
  refine step (a := 27) m43a29 ?_
  refine step (a := 26) m43a28 ?_
  refine step (a := 25) m43a27 ?_
  refine step (a := 24) m43a26 ?_
  refine step (a := 23) m43a25 ?_
  refine step (a := 22) m43a24 ?_
  refine step (a := 21) m43a23 ?_
  refine step (a := 20) m43a22 ?_
  refine step (a := 19) m43a21 ?_
  refine step (a := 18) m43a20 ?_
  refine step (a := 17) m43a19 ?_
  refine step (a := 16) m43a18 ?_
  refine step (a := 15) m43a17 ?_
  refine step (a := 14) m43a16 ?_
  refine step (a := 13) m43a15 ?_
  refine step (a := 12) m43a14 ?_
  refine step (a := 11) m43a13 ?_
  refine step (a := 10) m43a12 ?_
  refine step (a := 9) m43a11 ?_
  refine step (a := 8) m43a10 ?_
  refine step (a := 7) m43a9 ?_
  refine step (a := 6) m43a8 ?_
  refine step (a := 5) m43a7 ?_
  refine step (a := 4) m43a6 ?_
  refine step (a := 3) m43a5 ?_
  refine step (a := 2) m43a4 ?_
  refine step (a := 1) m43a3 ?_
  refine step (a := 0) m43a2 ?_
  rfl

private theorem m44a2 : checkFirst 44 1 2 = true := by decide +kernel
private theorem m44a3 : checkFirst 44 1 3 = true := by decide +kernel
private theorem m44a4 : checkFirst 44 1 4 = true := by decide +kernel
private theorem m44a5 : checkFirst 44 1 5 = true := by decide +kernel
private theorem m44a6 : checkFirst 44 1 6 = true := by decide +kernel
private theorem m44a7 : checkFirst 44 1 7 = true := by decide +kernel
private theorem m44a8 : checkFirst 44 1 8 = true := by decide +kernel
private theorem m44a9 : checkFirst 44 1 9 = true := by decide +kernel
private theorem m44a10 : checkFirst 44 1 10 = true := by decide +kernel
private theorem m44a11 : checkFirst 44 1 11 = true := by decide +kernel
private theorem m44a12 : checkFirst 44 1 12 = true := by decide +kernel
private theorem m44a13 : checkFirst 44 1 13 = true := by decide +kernel
private theorem m44a14 : checkFirst 44 1 14 = true := by decide +kernel
private theorem m44a15 : checkFirst 44 1 15 = true := by decide +kernel
private theorem m44a16 : checkFirst 44 1 16 = true := by decide +kernel
private theorem m44a17 : checkFirst 44 1 17 = true := by decide +kernel
private theorem m44a18 : checkFirst 44 1 18 = true := by decide +kernel
private theorem m44a19 : checkFirst 44 1 19 = true := by decide +kernel
private theorem m44a20 : checkFirst 44 1 20 = true := by decide +kernel
private theorem m44a21 : checkFirst 44 1 21 = true := by decide +kernel
private theorem m44a22 : checkFirst 44 1 22 = true := by decide +kernel
private theorem m44a23 : checkFirst 44 1 23 = true := by decide +kernel
private theorem m44a24 : checkFirst 44 1 24 = true := by decide +kernel
private theorem m44a25 : checkFirst 44 1 25 = true := by decide +kernel
private theorem m44a26 : checkFirst 44 1 26 = true := by decide +kernel
private theorem m44a27 : checkFirst 44 1 27 = true := by decide +kernel
private theorem m44a28 : checkFirst 44 1 28 = true := by decide +kernel
private theorem m44a29 : checkFirst 44 1 29 = true := by decide +kernel
private theorem m44a30 : checkFirst 44 1 30 = true := by decide +kernel
private theorem m44a31 : checkFirst 44 1 31 = true := by decide +kernel
private theorem m44a32 : checkFirst 44 1 32 = true := by decide +kernel
private theorem m44a33 : checkFirst 44 1 33 = true := by decide +kernel
private theorem m44a34 : checkFirst 44 1 34 = true := by decide +kernel
private theorem m44a35 : checkFirst 44 1 35 = true := by decide +kernel
private theorem m44a36 : checkFirst 44 1 36 = true := by decide +kernel
private theorem m44a37 : checkFirst 44 1 37 = true := by decide +kernel
private theorem m44a38 : checkFirst 44 1 38 = true := by decide +kernel
private theorem m44a39 : checkFirst 44 1 39 = true := by decide +kernel
private theorem m44a40 : checkFirst 44 1 40 = true := by decide +kernel
private theorem m44a41 : checkFirst 44 1 41 = true := by decide +kernel
private theorem m44a42 : checkFirst 44 1 42 = true := by decide +kernel
private theorem m44a43 : checkFirst 44 1 43 = true := by decide +kernel

private theorem m44rest : other 44 = true := by decide +kernel

theorem m44 : tested 44 = true := by
  refine combine ?_ m44rest
  refine step (a := 41) m44a43 ?_
  refine step (a := 40) m44a42 ?_
  refine step (a := 39) m44a41 ?_
  refine step (a := 38) m44a40 ?_
  refine step (a := 37) m44a39 ?_
  refine step (a := 36) m44a38 ?_
  refine step (a := 35) m44a37 ?_
  refine step (a := 34) m44a36 ?_
  refine step (a := 33) m44a35 ?_
  refine step (a := 32) m44a34 ?_
  refine step (a := 31) m44a33 ?_
  refine step (a := 30) m44a32 ?_
  refine step (a := 29) m44a31 ?_
  refine step (a := 28) m44a30 ?_
  refine step (a := 27) m44a29 ?_
  refine step (a := 26) m44a28 ?_
  refine step (a := 25) m44a27 ?_
  refine step (a := 24) m44a26 ?_
  refine step (a := 23) m44a25 ?_
  refine step (a := 22) m44a24 ?_
  refine step (a := 21) m44a23 ?_
  refine step (a := 20) m44a22 ?_
  refine step (a := 19) m44a21 ?_
  refine step (a := 18) m44a20 ?_
  refine step (a := 17) m44a19 ?_
  refine step (a := 16) m44a18 ?_
  refine step (a := 15) m44a17 ?_
  refine step (a := 14) m44a16 ?_
  refine step (a := 13) m44a15 ?_
  refine step (a := 12) m44a14 ?_
  refine step (a := 11) m44a13 ?_
  refine step (a := 10) m44a12 ?_
  refine step (a := 9) m44a11 ?_
  refine step (a := 8) m44a10 ?_
  refine step (a := 7) m44a9 ?_
  refine step (a := 6) m44a8 ?_
  refine step (a := 5) m44a7 ?_
  refine step (a := 4) m44a6 ?_
  refine step (a := 3) m44a5 ?_
  refine step (a := 2) m44a4 ?_
  refine step (a := 1) m44a3 ?_
  refine step (a := 0) m44a2 ?_
  rfl

private theorem m45a2 : checkFirst 45 1 2 = true := by decide +kernel
private theorem m45a3 : checkFirst 45 1 3 = true := by decide +kernel
private theorem m45a4 : checkFirst 45 1 4 = true := by decide +kernel
private theorem m45a5 : checkFirst 45 1 5 = true := by decide +kernel
private theorem m45a6 : checkFirst 45 1 6 = true := by decide +kernel
private theorem m45a7 : checkFirst 45 1 7 = true := by decide +kernel
private theorem m45a8 : checkFirst 45 1 8 = true := by decide +kernel
private theorem m45a9 : checkFirst 45 1 9 = true := by decide +kernel
private theorem m45a10 : checkFirst 45 1 10 = true := by decide +kernel
private theorem m45a11 : checkFirst 45 1 11 = true := by decide +kernel
private theorem m45a12 : checkFirst 45 1 12 = true := by decide +kernel
private theorem m45a13 : checkFirst 45 1 13 = true := by decide +kernel
private theorem m45a14 : checkFirst 45 1 14 = true := by decide +kernel
private theorem m45a15 : checkFirst 45 1 15 = true := by decide +kernel
private theorem m45a16 : checkFirst 45 1 16 = true := by decide +kernel
private theorem m45a17 : checkFirst 45 1 17 = true := by decide +kernel
private theorem m45a18 : checkFirst 45 1 18 = true := by decide +kernel
private theorem m45a19 : checkFirst 45 1 19 = true := by decide +kernel
private theorem m45a20 : checkFirst 45 1 20 = true := by decide +kernel
private theorem m45a21 : checkFirst 45 1 21 = true := by decide +kernel
private theorem m45a22 : checkFirst 45 1 22 = true := by decide +kernel
private theorem m45a23 : checkFirst 45 1 23 = true := by decide +kernel
private theorem m45a24 : checkFirst 45 1 24 = true := by decide +kernel
private theorem m45a25 : checkFirst 45 1 25 = true := by decide +kernel
private theorem m45a26 : checkFirst 45 1 26 = true := by decide +kernel
private theorem m45a27 : checkFirst 45 1 27 = true := by decide +kernel
private theorem m45a28 : checkFirst 45 1 28 = true := by decide +kernel
private theorem m45a29 : checkFirst 45 1 29 = true := by decide +kernel
private theorem m45a30 : checkFirst 45 1 30 = true := by decide +kernel
private theorem m45a31 : checkFirst 45 1 31 = true := by decide +kernel
private theorem m45a32 : checkFirst 45 1 32 = true := by decide +kernel
private theorem m45a33 : checkFirst 45 1 33 = true := by decide +kernel
private theorem m45a34 : checkFirst 45 1 34 = true := by decide +kernel
private theorem m45a35 : checkFirst 45 1 35 = true := by decide +kernel
private theorem m45a36 : checkFirst 45 1 36 = true := by decide +kernel
private theorem m45a37 : checkFirst 45 1 37 = true := by decide +kernel
private theorem m45a38 : checkFirst 45 1 38 = true := by decide +kernel
private theorem m45a39 : checkFirst 45 1 39 = true := by decide +kernel
private theorem m45a40 : checkFirst 45 1 40 = true := by decide +kernel
private theorem m45a41 : checkFirst 45 1 41 = true := by decide +kernel
private theorem m45a42 : checkFirst 45 1 42 = true := by decide +kernel
private theorem m45a43 : checkFirst 45 1 43 = true := by decide +kernel
private theorem m45a44 : checkFirst 45 1 44 = true := by decide +kernel

private theorem m45rest : other 45 = true := by decide +kernel

theorem m45 : tested 45 = true := by
  refine combine ?_ m45rest
  refine step (a := 42) m45a44 ?_
  refine step (a := 41) m45a43 ?_
  refine step (a := 40) m45a42 ?_
  refine step (a := 39) m45a41 ?_
  refine step (a := 38) m45a40 ?_
  refine step (a := 37) m45a39 ?_
  refine step (a := 36) m45a38 ?_
  refine step (a := 35) m45a37 ?_
  refine step (a := 34) m45a36 ?_
  refine step (a := 33) m45a35 ?_
  refine step (a := 32) m45a34 ?_
  refine step (a := 31) m45a33 ?_
  refine step (a := 30) m45a32 ?_
  refine step (a := 29) m45a31 ?_
  refine step (a := 28) m45a30 ?_
  refine step (a := 27) m45a29 ?_
  refine step (a := 26) m45a28 ?_
  refine step (a := 25) m45a27 ?_
  refine step (a := 24) m45a26 ?_
  refine step (a := 23) m45a25 ?_
  refine step (a := 22) m45a24 ?_
  refine step (a := 21) m45a23 ?_
  refine step (a := 20) m45a22 ?_
  refine step (a := 19) m45a21 ?_
  refine step (a := 18) m45a20 ?_
  refine step (a := 17) m45a19 ?_
  refine step (a := 16) m45a18 ?_
  refine step (a := 15) m45a17 ?_
  refine step (a := 14) m45a16 ?_
  refine step (a := 13) m45a15 ?_
  refine step (a := 12) m45a14 ?_
  refine step (a := 11) m45a13 ?_
  refine step (a := 10) m45a12 ?_
  refine step (a := 9) m45a11 ?_
  refine step (a := 8) m45a10 ?_
  refine step (a := 7) m45a9 ?_
  refine step (a := 6) m45a8 ?_
  refine step (a := 5) m45a7 ?_
  refine step (a := 4) m45a6 ?_
  refine step (a := 3) m45a5 ?_
  refine step (a := 2) m45a4 ?_
  refine step (a := 1) m45a3 ?_
  refine step (a := 0) m45a2 ?_
  rfl

private theorem m46a2 : checkFirst 46 1 2 = true := by decide +kernel
private theorem m46a3 : checkFirst 46 1 3 = true := by decide +kernel
private theorem m46a4 : checkFirst 46 1 4 = true := by decide +kernel
private theorem m46a5 : checkFirst 46 1 5 = true := by decide +kernel
private theorem m46a6 : checkFirst 46 1 6 = true := by decide +kernel
private theorem m46a7 : checkFirst 46 1 7 = true := by decide +kernel
private theorem m46a8 : checkFirst 46 1 8 = true := by decide +kernel
private theorem m46a9 : checkFirst 46 1 9 = true := by decide +kernel
private theorem m46a10 : checkFirst 46 1 10 = true := by decide +kernel
private theorem m46a11 : checkFirst 46 1 11 = true := by decide +kernel
private theorem m46a12 : checkFirst 46 1 12 = true := by decide +kernel
private theorem m46a13 : checkFirst 46 1 13 = true := by decide +kernel
private theorem m46a14 : checkFirst 46 1 14 = true := by decide +kernel
private theorem m46a15 : checkFirst 46 1 15 = true := by decide +kernel
private theorem m46a16 : checkFirst 46 1 16 = true := by decide +kernel
private theorem m46a17 : checkFirst 46 1 17 = true := by decide +kernel
private theorem m46a18 : checkFirst 46 1 18 = true := by decide +kernel
private theorem m46a19 : checkFirst 46 1 19 = true := by decide +kernel
private theorem m46a20 : checkFirst 46 1 20 = true := by decide +kernel
private theorem m46a21 : checkFirst 46 1 21 = true := by decide +kernel
private theorem m46a22 : checkFirst 46 1 22 = true := by decide +kernel
private theorem m46a23 : checkFirst 46 1 23 = true := by decide +kernel
private theorem m46a24 : checkFirst 46 1 24 = true := by decide +kernel
private theorem m46a25 : checkFirst 46 1 25 = true := by decide +kernel
private theorem m46a26 : checkFirst 46 1 26 = true := by decide +kernel
private theorem m46a27 : checkFirst 46 1 27 = true := by decide +kernel
private theorem m46a28 : checkFirst 46 1 28 = true := by decide +kernel
private theorem m46a29 : checkFirst 46 1 29 = true := by decide +kernel
private theorem m46a30 : checkFirst 46 1 30 = true := by decide +kernel
private theorem m46a31 : checkFirst 46 1 31 = true := by decide +kernel
private theorem m46a32 : checkFirst 46 1 32 = true := by decide +kernel
private theorem m46a33 : checkFirst 46 1 33 = true := by decide +kernel
private theorem m46a34 : checkFirst 46 1 34 = true := by decide +kernel
private theorem m46a35 : checkFirst 46 1 35 = true := by decide +kernel
private theorem m46a36 : checkFirst 46 1 36 = true := by decide +kernel
private theorem m46a37 : checkFirst 46 1 37 = true := by decide +kernel
private theorem m46a38 : checkFirst 46 1 38 = true := by decide +kernel
private theorem m46a39 : checkFirst 46 1 39 = true := by decide +kernel
private theorem m46a40 : checkFirst 46 1 40 = true := by decide +kernel
private theorem m46a41 : checkFirst 46 1 41 = true := by decide +kernel
private theorem m46a42 : checkFirst 46 1 42 = true := by decide +kernel
private theorem m46a43 : checkFirst 46 1 43 = true := by decide +kernel
private theorem m46a44 : checkFirst 46 1 44 = true := by decide +kernel
private theorem m46a45 : checkFirst 46 1 45 = true := by decide +kernel

private theorem m46rest : other 46 = true := by decide +kernel

theorem m46 : tested 46 = true := by
  refine combine ?_ m46rest
  refine step (a := 43) m46a45 ?_
  refine step (a := 42) m46a44 ?_
  refine step (a := 41) m46a43 ?_
  refine step (a := 40) m46a42 ?_
  refine step (a := 39) m46a41 ?_
  refine step (a := 38) m46a40 ?_
  refine step (a := 37) m46a39 ?_
  refine step (a := 36) m46a38 ?_
  refine step (a := 35) m46a37 ?_
  refine step (a := 34) m46a36 ?_
  refine step (a := 33) m46a35 ?_
  refine step (a := 32) m46a34 ?_
  refine step (a := 31) m46a33 ?_
  refine step (a := 30) m46a32 ?_
  refine step (a := 29) m46a31 ?_
  refine step (a := 28) m46a30 ?_
  refine step (a := 27) m46a29 ?_
  refine step (a := 26) m46a28 ?_
  refine step (a := 25) m46a27 ?_
  refine step (a := 24) m46a26 ?_
  refine step (a := 23) m46a25 ?_
  refine step (a := 22) m46a24 ?_
  refine step (a := 21) m46a23 ?_
  refine step (a := 20) m46a22 ?_
  refine step (a := 19) m46a21 ?_
  refine step (a := 18) m46a20 ?_
  refine step (a := 17) m46a19 ?_
  refine step (a := 16) m46a18 ?_
  refine step (a := 15) m46a17 ?_
  refine step (a := 14) m46a16 ?_
  refine step (a := 13) m46a15 ?_
  refine step (a := 12) m46a14 ?_
  refine step (a := 11) m46a13 ?_
  refine step (a := 10) m46a12 ?_
  refine step (a := 9) m46a11 ?_
  refine step (a := 8) m46a10 ?_
  refine step (a := 7) m46a9 ?_
  refine step (a := 6) m46a8 ?_
  refine step (a := 5) m46a7 ?_
  refine step (a := 4) m46a6 ?_
  refine step (a := 3) m46a5 ?_
  refine step (a := 2) m46a4 ?_
  refine step (a := 1) m46a3 ?_
  refine step (a := 0) m46a2 ?_
  rfl

end Wilf.Six.Sumset
