module

public import Wilf.Six.Sumset.Scan

/-! Each declaration checks a slice small enough for kernel reduction. -/

@[expose] public section
namespace Wilf.Six.Sumset

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

private theorem m47a2 : checkFirst 47 1 2 = true := by decide +kernel
private theorem m47a3 : checkFirst 47 1 3 = true := by decide +kernel
private theorem m47a4 : checkFirst 47 1 4 = true := by decide +kernel
private theorem m47a5 : checkFirst 47 1 5 = true := by decide +kernel
private theorem m47a6 : checkFirst 47 1 6 = true := by decide +kernel
private theorem m47a7 : checkFirst 47 1 7 = true := by decide +kernel
private theorem m47a8 : checkFirst 47 1 8 = true := by decide +kernel
private theorem m47a9 : checkFirst 47 1 9 = true := by decide +kernel
private theorem m47a10 : checkFirst 47 1 10 = true := by decide +kernel
private theorem m47a11 : checkFirst 47 1 11 = true := by decide +kernel
private theorem m47a12 : checkFirst 47 1 12 = true := by decide +kernel
private theorem m47a13 : checkFirst 47 1 13 = true := by decide +kernel
private theorem m47a14 : checkFirst 47 1 14 = true := by decide +kernel
private theorem m47a15 : checkFirst 47 1 15 = true := by decide +kernel
private theorem m47a16 : checkFirst 47 1 16 = true := by decide +kernel
private theorem m47a17 : checkFirst 47 1 17 = true := by decide +kernel
private theorem m47a18 : checkFirst 47 1 18 = true := by decide +kernel
private theorem m47a19 : checkFirst 47 1 19 = true := by decide +kernel
private theorem m47a20 : checkFirst 47 1 20 = true := by decide +kernel
private theorem m47a21 : checkFirst 47 1 21 = true := by decide +kernel
private theorem m47a22 : checkFirst 47 1 22 = true := by decide +kernel
private theorem m47a23 : checkFirst 47 1 23 = true := by decide +kernel
private theorem m47a24 : checkFirst 47 1 24 = true := by decide +kernel
private theorem m47a25 : checkFirst 47 1 25 = true := by decide +kernel
private theorem m47a26 : checkFirst 47 1 26 = true := by decide +kernel
private theorem m47a27 : checkFirst 47 1 27 = true := by decide +kernel
private theorem m47a28 : checkFirst 47 1 28 = true := by decide +kernel
private theorem m47a29 : checkFirst 47 1 29 = true := by decide +kernel
private theorem m47a30 : checkFirst 47 1 30 = true := by decide +kernel
private theorem m47a31 : checkFirst 47 1 31 = true := by decide +kernel
private theorem m47a32 : checkFirst 47 1 32 = true := by decide +kernel
private theorem m47a33 : checkFirst 47 1 33 = true := by decide +kernel
private theorem m47a34 : checkFirst 47 1 34 = true := by decide +kernel
private theorem m47a35 : checkFirst 47 1 35 = true := by decide +kernel
private theorem m47a36 : checkFirst 47 1 36 = true := by decide +kernel
private theorem m47a37 : checkFirst 47 1 37 = true := by decide +kernel
private theorem m47a38 : checkFirst 47 1 38 = true := by decide +kernel
private theorem m47a39 : checkFirst 47 1 39 = true := by decide +kernel
private theorem m47a40 : checkFirst 47 1 40 = true := by decide +kernel
private theorem m47a41 : checkFirst 47 1 41 = true := by decide +kernel
private theorem m47a42 : checkFirst 47 1 42 = true := by decide +kernel
private theorem m47a43 : checkFirst 47 1 43 = true := by decide +kernel
private theorem m47a44 : checkFirst 47 1 44 = true := by decide +kernel
private theorem m47a45 : checkFirst 47 1 45 = true := by decide +kernel
private theorem m47a46 : checkFirst 47 1 46 = true := by decide +kernel

private theorem m47rest : other 47 = true := by decide +kernel

theorem m47 : tested 47 = true := by
  refine combine ?_ m47rest
  refine step (a := 44) m47a46 ?_
  refine step (a := 43) m47a45 ?_
  refine step (a := 42) m47a44 ?_
  refine step (a := 41) m47a43 ?_
  refine step (a := 40) m47a42 ?_
  refine step (a := 39) m47a41 ?_
  refine step (a := 38) m47a40 ?_
  refine step (a := 37) m47a39 ?_
  refine step (a := 36) m47a38 ?_
  refine step (a := 35) m47a37 ?_
  refine step (a := 34) m47a36 ?_
  refine step (a := 33) m47a35 ?_
  refine step (a := 32) m47a34 ?_
  refine step (a := 31) m47a33 ?_
  refine step (a := 30) m47a32 ?_
  refine step (a := 29) m47a31 ?_
  refine step (a := 28) m47a30 ?_
  refine step (a := 27) m47a29 ?_
  refine step (a := 26) m47a28 ?_
  refine step (a := 25) m47a27 ?_
  refine step (a := 24) m47a26 ?_
  refine step (a := 23) m47a25 ?_
  refine step (a := 22) m47a24 ?_
  refine step (a := 21) m47a23 ?_
  refine step (a := 20) m47a22 ?_
  refine step (a := 19) m47a21 ?_
  refine step (a := 18) m47a20 ?_
  refine step (a := 17) m47a19 ?_
  refine step (a := 16) m47a18 ?_
  refine step (a := 15) m47a17 ?_
  refine step (a := 14) m47a16 ?_
  refine step (a := 13) m47a15 ?_
  refine step (a := 12) m47a14 ?_
  refine step (a := 11) m47a13 ?_
  refine step (a := 10) m47a12 ?_
  refine step (a := 9) m47a11 ?_
  refine step (a := 8) m47a10 ?_
  refine step (a := 7) m47a9 ?_
  refine step (a := 6) m47a8 ?_
  refine step (a := 5) m47a7 ?_
  refine step (a := 4) m47a6 ?_
  refine step (a := 3) m47a5 ?_
  refine step (a := 2) m47a4 ?_
  refine step (a := 1) m47a3 ?_
  refine step (a := 0) m47a2 ?_
  rfl

private theorem m48a2 : checkFirst 48 1 2 = true := by decide +kernel
private theorem m48a3 : checkFirst 48 1 3 = true := by decide +kernel
private theorem m48a4 : checkFirst 48 1 4 = true := by decide +kernel
private theorem m48a5 : checkFirst 48 1 5 = true := by decide +kernel
private theorem m48a6 : checkFirst 48 1 6 = true := by decide +kernel
private theorem m48a7 : checkFirst 48 1 7 = true := by decide +kernel
private theorem m48a8 : checkFirst 48 1 8 = true := by decide +kernel
private theorem m48a9 : checkFirst 48 1 9 = true := by decide +kernel
private theorem m48a10 : checkFirst 48 1 10 = true := by decide +kernel
private theorem m48a11 : checkFirst 48 1 11 = true := by decide +kernel
private theorem m48a12 : checkFirst 48 1 12 = true := by decide +kernel
private theorem m48a13 : checkFirst 48 1 13 = true := by decide +kernel
private theorem m48a14 : checkFirst 48 1 14 = true := by decide +kernel
private theorem m48a15 : checkFirst 48 1 15 = true := by decide +kernel
private theorem m48a16 : checkFirst 48 1 16 = true := by decide +kernel
private theorem m48a17 : checkFirst 48 1 17 = true := by decide +kernel
private theorem m48a18 : checkFirst 48 1 18 = true := by decide +kernel
private theorem m48a19 : checkFirst 48 1 19 = true := by decide +kernel
private theorem m48a20 : checkFirst 48 1 20 = true := by decide +kernel
private theorem m48a21 : checkFirst 48 1 21 = true := by decide +kernel
private theorem m48a22 : checkFirst 48 1 22 = true := by decide +kernel
private theorem m48a23 : checkFirst 48 1 23 = true := by decide +kernel
private theorem m48a24 : checkFirst 48 1 24 = true := by decide +kernel
private theorem m48a25 : checkFirst 48 1 25 = true := by decide +kernel
private theorem m48a26 : checkFirst 48 1 26 = true := by decide +kernel
private theorem m48a27 : checkFirst 48 1 27 = true := by decide +kernel
private theorem m48a28 : checkFirst 48 1 28 = true := by decide +kernel
private theorem m48a29 : checkFirst 48 1 29 = true := by decide +kernel
private theorem m48a30 : checkFirst 48 1 30 = true := by decide +kernel
private theorem m48a31 : checkFirst 48 1 31 = true := by decide +kernel
private theorem m48a32 : checkFirst 48 1 32 = true := by decide +kernel
private theorem m48a33 : checkFirst 48 1 33 = true := by decide +kernel
private theorem m48a34 : checkFirst 48 1 34 = true := by decide +kernel
private theorem m48a35 : checkFirst 48 1 35 = true := by decide +kernel
private theorem m48a36 : checkFirst 48 1 36 = true := by decide +kernel
private theorem m48a37 : checkFirst 48 1 37 = true := by decide +kernel
private theorem m48a38 : checkFirst 48 1 38 = true := by decide +kernel
private theorem m48a39 : checkFirst 48 1 39 = true := by decide +kernel
private theorem m48a40 : checkFirst 48 1 40 = true := by decide +kernel
private theorem m48a41 : checkFirst 48 1 41 = true := by decide +kernel
private theorem m48a42 : checkFirst 48 1 42 = true := by decide +kernel
private theorem m48a43 : checkFirst 48 1 43 = true := by decide +kernel
private theorem m48a44 : checkFirst 48 1 44 = true := by decide +kernel
private theorem m48a45 : checkFirst 48 1 45 = true := by decide +kernel
private theorem m48a46 : checkFirst 48 1 46 = true := by decide +kernel
private theorem m48a47 : checkFirst 48 1 47 = true := by decide +kernel

private theorem m48rest : other 48 = true := by decide +kernel

theorem m48 : tested 48 = true := by
  refine combine ?_ m48rest
  refine step (a := 45) m48a47 ?_
  refine step (a := 44) m48a46 ?_
  refine step (a := 43) m48a45 ?_
  refine step (a := 42) m48a44 ?_
  refine step (a := 41) m48a43 ?_
  refine step (a := 40) m48a42 ?_
  refine step (a := 39) m48a41 ?_
  refine step (a := 38) m48a40 ?_
  refine step (a := 37) m48a39 ?_
  refine step (a := 36) m48a38 ?_
  refine step (a := 35) m48a37 ?_
  refine step (a := 34) m48a36 ?_
  refine step (a := 33) m48a35 ?_
  refine step (a := 32) m48a34 ?_
  refine step (a := 31) m48a33 ?_
  refine step (a := 30) m48a32 ?_
  refine step (a := 29) m48a31 ?_
  refine step (a := 28) m48a30 ?_
  refine step (a := 27) m48a29 ?_
  refine step (a := 26) m48a28 ?_
  refine step (a := 25) m48a27 ?_
  refine step (a := 24) m48a26 ?_
  refine step (a := 23) m48a25 ?_
  refine step (a := 22) m48a24 ?_
  refine step (a := 21) m48a23 ?_
  refine step (a := 20) m48a22 ?_
  refine step (a := 19) m48a21 ?_
  refine step (a := 18) m48a20 ?_
  refine step (a := 17) m48a19 ?_
  refine step (a := 16) m48a18 ?_
  refine step (a := 15) m48a17 ?_
  refine step (a := 14) m48a16 ?_
  refine step (a := 13) m48a15 ?_
  refine step (a := 12) m48a14 ?_
  refine step (a := 11) m48a13 ?_
  refine step (a := 10) m48a12 ?_
  refine step (a := 9) m48a11 ?_
  refine step (a := 8) m48a10 ?_
  refine step (a := 7) m48a9 ?_
  refine step (a := 6) m48a8 ?_
  refine step (a := 5) m48a7 ?_
  refine step (a := 4) m48a6 ?_
  refine step (a := 3) m48a5 ?_
  refine step (a := 2) m48a4 ?_
  refine step (a := 1) m48a3 ?_
  refine step (a := 0) m48a2 ?_
  rfl

private theorem m49a2 : checkFirst 49 1 2 = true := by decide +kernel
private theorem m49a3 : checkFirst 49 1 3 = true := by decide +kernel
private theorem m49a4 : checkFirst 49 1 4 = true := by decide +kernel
private theorem m49a5 : checkFirst 49 1 5 = true := by decide +kernel
private theorem m49a6 : checkFirst 49 1 6 = true := by decide +kernel
private theorem m49a7 : checkFirst 49 1 7 = true := by decide +kernel
private theorem m49a8 : checkFirst 49 1 8 = true := by decide +kernel
private theorem m49a9 : checkFirst 49 1 9 = true := by decide +kernel
private theorem m49a10 : checkFirst 49 1 10 = true := by decide +kernel
private theorem m49a11 : checkFirst 49 1 11 = true := by decide +kernel
private theorem m49a12 : checkFirst 49 1 12 = true := by decide +kernel
private theorem m49a13 : checkFirst 49 1 13 = true := by decide +kernel
private theorem m49a14 : checkFirst 49 1 14 = true := by decide +kernel
private theorem m49a15 : checkFirst 49 1 15 = true := by decide +kernel
private theorem m49a16 : checkFirst 49 1 16 = true := by decide +kernel
private theorem m49a17 : checkFirst 49 1 17 = true := by decide +kernel
private theorem m49a18 : checkFirst 49 1 18 = true := by decide +kernel
private theorem m49a19 : checkFirst 49 1 19 = true := by decide +kernel
private theorem m49a20 : checkFirst 49 1 20 = true := by decide +kernel
private theorem m49a21 : checkFirst 49 1 21 = true := by decide +kernel
private theorem m49a22 : checkFirst 49 1 22 = true := by decide +kernel
private theorem m49a23 : checkFirst 49 1 23 = true := by decide +kernel
private theorem m49a24 : checkFirst 49 1 24 = true := by decide +kernel
private theorem m49a25 : checkFirst 49 1 25 = true := by decide +kernel
private theorem m49a26 : checkFirst 49 1 26 = true := by decide +kernel
private theorem m49a27 : checkFirst 49 1 27 = true := by decide +kernel
private theorem m49a28 : checkFirst 49 1 28 = true := by decide +kernel
private theorem m49a29 : checkFirst 49 1 29 = true := by decide +kernel
private theorem m49a30 : checkFirst 49 1 30 = true := by decide +kernel
private theorem m49a31 : checkFirst 49 1 31 = true := by decide +kernel
private theorem m49a32 : checkFirst 49 1 32 = true := by decide +kernel
private theorem m49a33 : checkFirst 49 1 33 = true := by decide +kernel
private theorem m49a34 : checkFirst 49 1 34 = true := by decide +kernel
private theorem m49a35 : checkFirst 49 1 35 = true := by decide +kernel
private theorem m49a36 : checkFirst 49 1 36 = true := by decide +kernel
private theorem m49a37 : checkFirst 49 1 37 = true := by decide +kernel
private theorem m49a38 : checkFirst 49 1 38 = true := by decide +kernel
private theorem m49a39 : checkFirst 49 1 39 = true := by decide +kernel
private theorem m49a40 : checkFirst 49 1 40 = true := by decide +kernel
private theorem m49a41 : checkFirst 49 1 41 = true := by decide +kernel
private theorem m49a42 : checkFirst 49 1 42 = true := by decide +kernel
private theorem m49a43 : checkFirst 49 1 43 = true := by decide +kernel
private theorem m49a44 : checkFirst 49 1 44 = true := by decide +kernel
private theorem m49a45 : checkFirst 49 1 45 = true := by decide +kernel
private theorem m49a46 : checkFirst 49 1 46 = true := by decide +kernel
private theorem m49a47 : checkFirst 49 1 47 = true := by decide +kernel
private theorem m49a48 : checkFirst 49 1 48 = true := by decide +kernel

private theorem m49rest : other 49 = true := by decide +kernel

theorem m49 : tested 49 = true := by
  refine combine ?_ m49rest
  refine step (a := 46) m49a48 ?_
  refine step (a := 45) m49a47 ?_
  refine step (a := 44) m49a46 ?_
  refine step (a := 43) m49a45 ?_
  refine step (a := 42) m49a44 ?_
  refine step (a := 41) m49a43 ?_
  refine step (a := 40) m49a42 ?_
  refine step (a := 39) m49a41 ?_
  refine step (a := 38) m49a40 ?_
  refine step (a := 37) m49a39 ?_
  refine step (a := 36) m49a38 ?_
  refine step (a := 35) m49a37 ?_
  refine step (a := 34) m49a36 ?_
  refine step (a := 33) m49a35 ?_
  refine step (a := 32) m49a34 ?_
  refine step (a := 31) m49a33 ?_
  refine step (a := 30) m49a32 ?_
  refine step (a := 29) m49a31 ?_
  refine step (a := 28) m49a30 ?_
  refine step (a := 27) m49a29 ?_
  refine step (a := 26) m49a28 ?_
  refine step (a := 25) m49a27 ?_
  refine step (a := 24) m49a26 ?_
  refine step (a := 23) m49a25 ?_
  refine step (a := 22) m49a24 ?_
  refine step (a := 21) m49a23 ?_
  refine step (a := 20) m49a22 ?_
  refine step (a := 19) m49a21 ?_
  refine step (a := 18) m49a20 ?_
  refine step (a := 17) m49a19 ?_
  refine step (a := 16) m49a18 ?_
  refine step (a := 15) m49a17 ?_
  refine step (a := 14) m49a16 ?_
  refine step (a := 13) m49a15 ?_
  refine step (a := 12) m49a14 ?_
  refine step (a := 11) m49a13 ?_
  refine step (a := 10) m49a12 ?_
  refine step (a := 9) m49a11 ?_
  refine step (a := 8) m49a10 ?_
  refine step (a := 7) m49a9 ?_
  refine step (a := 6) m49a8 ?_
  refine step (a := 5) m49a7 ?_
  refine step (a := 4) m49a6 ?_
  refine step (a := 3) m49a5 ?_
  refine step (a := 2) m49a4 ?_
  refine step (a := 1) m49a3 ?_
  refine step (a := 0) m49a2 ?_
  rfl

private theorem m50a2 : checkFirst 50 1 2 = true := by decide +kernel
private theorem m50a3 : checkFirst 50 1 3 = true := by decide +kernel
private theorem m50a4 : checkFirst 50 1 4 = true := by decide +kernel
private theorem m50a5 : checkFirst 50 1 5 = true := by decide +kernel
private theorem m50a6 : checkFirst 50 1 6 = true := by decide +kernel
private theorem m50a7 : checkFirst 50 1 7 = true := by decide +kernel
private theorem m50a8 : checkFirst 50 1 8 = true := by decide +kernel
private theorem m50a9 : checkFirst 50 1 9 = true := by decide +kernel
private theorem m50a10 : checkFirst 50 1 10 = true := by decide +kernel
private theorem m50a11 : checkFirst 50 1 11 = true := by decide +kernel
private theorem m50a12 : checkFirst 50 1 12 = true := by decide +kernel
private theorem m50a13 : checkFirst 50 1 13 = true := by decide +kernel
private theorem m50a14 : checkFirst 50 1 14 = true := by decide +kernel
private theorem m50a15 : checkFirst 50 1 15 = true := by decide +kernel
private theorem m50a16 : checkFirst 50 1 16 = true := by decide +kernel
private theorem m50a17 : checkFirst 50 1 17 = true := by decide +kernel
private theorem m50a18 : checkFirst 50 1 18 = true := by decide +kernel
private theorem m50a19 : checkFirst 50 1 19 = true := by decide +kernel
private theorem m50a20 : checkFirst 50 1 20 = true := by decide +kernel
private theorem m50a21 : checkFirst 50 1 21 = true := by decide +kernel
private theorem m50a22 : checkFirst 50 1 22 = true := by decide +kernel
private theorem m50a23 : checkFirst 50 1 23 = true := by decide +kernel
private theorem m50a24 : checkFirst 50 1 24 = true := by decide +kernel
private theorem m50a25 : checkFirst 50 1 25 = true := by decide +kernel
private theorem m50a26 : checkFirst 50 1 26 = true := by decide +kernel
private theorem m50a27 : checkFirst 50 1 27 = true := by decide +kernel
private theorem m50a28 : checkFirst 50 1 28 = true := by decide +kernel
private theorem m50a29 : checkFirst 50 1 29 = true := by decide +kernel
private theorem m50a30 : checkFirst 50 1 30 = true := by decide +kernel
private theorem m50a31 : checkFirst 50 1 31 = true := by decide +kernel
private theorem m50a32 : checkFirst 50 1 32 = true := by decide +kernel
private theorem m50a33 : checkFirst 50 1 33 = true := by decide +kernel
private theorem m50a34 : checkFirst 50 1 34 = true := by decide +kernel
private theorem m50a35 : checkFirst 50 1 35 = true := by decide +kernel
private theorem m50a36 : checkFirst 50 1 36 = true := by decide +kernel
private theorem m50a37 : checkFirst 50 1 37 = true := by decide +kernel
private theorem m50a38 : checkFirst 50 1 38 = true := by decide +kernel
private theorem m50a39 : checkFirst 50 1 39 = true := by decide +kernel
private theorem m50a40 : checkFirst 50 1 40 = true := by decide +kernel
private theorem m50a41 : checkFirst 50 1 41 = true := by decide +kernel
private theorem m50a42 : checkFirst 50 1 42 = true := by decide +kernel
private theorem m50a43 : checkFirst 50 1 43 = true := by decide +kernel
private theorem m50a44 : checkFirst 50 1 44 = true := by decide +kernel
private theorem m50a45 : checkFirst 50 1 45 = true := by decide +kernel
private theorem m50a46 : checkFirst 50 1 46 = true := by decide +kernel
private theorem m50a47 : checkFirst 50 1 47 = true := by decide +kernel
private theorem m50a48 : checkFirst 50 1 48 = true := by decide +kernel
private theorem m50a49 : checkFirst 50 1 49 = true := by decide +kernel

private theorem m50rest : other 50 = true := by decide +kernel

theorem m50 : tested 50 = true := by
  refine combine ?_ m50rest
  refine step (a := 47) m50a49 ?_
  refine step (a := 46) m50a48 ?_
  refine step (a := 45) m50a47 ?_
  refine step (a := 44) m50a46 ?_
  refine step (a := 43) m50a45 ?_
  refine step (a := 42) m50a44 ?_
  refine step (a := 41) m50a43 ?_
  refine step (a := 40) m50a42 ?_
  refine step (a := 39) m50a41 ?_
  refine step (a := 38) m50a40 ?_
  refine step (a := 37) m50a39 ?_
  refine step (a := 36) m50a38 ?_
  refine step (a := 35) m50a37 ?_
  refine step (a := 34) m50a36 ?_
  refine step (a := 33) m50a35 ?_
  refine step (a := 32) m50a34 ?_
  refine step (a := 31) m50a33 ?_
  refine step (a := 30) m50a32 ?_
  refine step (a := 29) m50a31 ?_
  refine step (a := 28) m50a30 ?_
  refine step (a := 27) m50a29 ?_
  refine step (a := 26) m50a28 ?_
  refine step (a := 25) m50a27 ?_
  refine step (a := 24) m50a26 ?_
  refine step (a := 23) m50a25 ?_
  refine step (a := 22) m50a24 ?_
  refine step (a := 21) m50a23 ?_
  refine step (a := 20) m50a22 ?_
  refine step (a := 19) m50a21 ?_
  refine step (a := 18) m50a20 ?_
  refine step (a := 17) m50a19 ?_
  refine step (a := 16) m50a18 ?_
  refine step (a := 15) m50a17 ?_
  refine step (a := 14) m50a16 ?_
  refine step (a := 13) m50a15 ?_
  refine step (a := 12) m50a14 ?_
  refine step (a := 11) m50a13 ?_
  refine step (a := 10) m50a12 ?_
  refine step (a := 9) m50a11 ?_
  refine step (a := 8) m50a10 ?_
  refine step (a := 7) m50a9 ?_
  refine step (a := 6) m50a8 ?_
  refine step (a := 5) m50a7 ?_
  refine step (a := 4) m50a6 ?_
  refine step (a := 3) m50a5 ?_
  refine step (a := 2) m50a4 ?_
  refine step (a := 1) m50a3 ?_
  refine step (a := 0) m50a2 ?_
  rfl

end Wilf.Six.Sumset
