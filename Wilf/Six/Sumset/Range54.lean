module

public import Wilf.Six.Sumset.Scan

/-! Each declaration checks a slice small enough for kernel reduction. -/

@[expose] public section
namespace Wilf.Six.Sumset

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

private theorem m54a2 : checkFirst 54 1 2 = true := by decide +kernel
private theorem m54a3 : checkFirst 54 1 3 = true := by decide +kernel
private theorem m54a4 : checkFirst 54 1 4 = true := by decide +kernel
private theorem m54a5 : checkFirst 54 1 5 = true := by decide +kernel
private theorem m54a6 : checkFirst 54 1 6 = true := by decide +kernel
private theorem m54a7 : checkFirst 54 1 7 = true := by decide +kernel
private theorem m54a8 : checkFirst 54 1 8 = true := by decide +kernel
private theorem m54a9 : checkFirst 54 1 9 = true := by decide +kernel
private theorem m54a10 : checkFirst 54 1 10 = true := by decide +kernel
private theorem m54a11 : checkFirst 54 1 11 = true := by decide +kernel
private theorem m54a12 : checkFirst 54 1 12 = true := by decide +kernel
private theorem m54a13 : checkFirst 54 1 13 = true := by decide +kernel
private theorem m54a14 : checkFirst 54 1 14 = true := by decide +kernel
private theorem m54a15 : checkFirst 54 1 15 = true := by decide +kernel
private theorem m54a16 : checkFirst 54 1 16 = true := by decide +kernel
private theorem m54a17 : checkFirst 54 1 17 = true := by decide +kernel
private theorem m54a18 : checkFirst 54 1 18 = true := by decide +kernel
private theorem m54a19 : checkFirst 54 1 19 = true := by decide +kernel
private theorem m54a20 : checkFirst 54 1 20 = true := by decide +kernel
private theorem m54a21 : checkFirst 54 1 21 = true := by decide +kernel
private theorem m54a22 : checkFirst 54 1 22 = true := by decide +kernel
private theorem m54a23 : checkFirst 54 1 23 = true := by decide +kernel
private theorem m54a24 : checkFirst 54 1 24 = true := by decide +kernel
private theorem m54a25 : checkFirst 54 1 25 = true := by decide +kernel
private theorem m54a26 : checkFirst 54 1 26 = true := by decide +kernel
private theorem m54a27 : checkFirst 54 1 27 = true := by decide +kernel
private theorem m54a28 : checkFirst 54 1 28 = true := by decide +kernel
private theorem m54a29 : checkFirst 54 1 29 = true := by decide +kernel
private theorem m54a30 : checkFirst 54 1 30 = true := by decide +kernel
private theorem m54a31 : checkFirst 54 1 31 = true := by decide +kernel
private theorem m54a32 : checkFirst 54 1 32 = true := by decide +kernel
private theorem m54a33 : checkFirst 54 1 33 = true := by decide +kernel
private theorem m54a34 : checkFirst 54 1 34 = true := by decide +kernel
private theorem m54a35 : checkFirst 54 1 35 = true := by decide +kernel
private theorem m54a36 : checkFirst 54 1 36 = true := by decide +kernel
private theorem m54a37 : checkFirst 54 1 37 = true := by decide +kernel
private theorem m54a38 : checkFirst 54 1 38 = true := by decide +kernel
private theorem m54a39 : checkFirst 54 1 39 = true := by decide +kernel
private theorem m54a40 : checkFirst 54 1 40 = true := by decide +kernel
private theorem m54a41 : checkFirst 54 1 41 = true := by decide +kernel
private theorem m54a42 : checkFirst 54 1 42 = true := by decide +kernel
private theorem m54a43 : checkFirst 54 1 43 = true := by decide +kernel
private theorem m54a44 : checkFirst 54 1 44 = true := by decide +kernel
private theorem m54a45 : checkFirst 54 1 45 = true := by decide +kernel
private theorem m54a46 : checkFirst 54 1 46 = true := by decide +kernel
private theorem m54a47 : checkFirst 54 1 47 = true := by decide +kernel
private theorem m54a48 : checkFirst 54 1 48 = true := by decide +kernel
private theorem m54a49 : checkFirst 54 1 49 = true := by decide +kernel
private theorem m54a50 : checkFirst 54 1 50 = true := by decide +kernel
private theorem m54a51 : checkFirst 54 1 51 = true := by decide +kernel
private theorem m54a52 : checkFirst 54 1 52 = true := by decide +kernel
private theorem m54a53 : checkFirst 54 1 53 = true := by decide +kernel

private theorem m54rest : other 54 = true := by decide +kernel

theorem m54 : tested 54 = true := by
  refine combine ?_ m54rest
  refine step (a := 51) m54a53 ?_
  refine step (a := 50) m54a52 ?_
  refine step (a := 49) m54a51 ?_
  refine step (a := 48) m54a50 ?_
  refine step (a := 47) m54a49 ?_
  refine step (a := 46) m54a48 ?_
  refine step (a := 45) m54a47 ?_
  refine step (a := 44) m54a46 ?_
  refine step (a := 43) m54a45 ?_
  refine step (a := 42) m54a44 ?_
  refine step (a := 41) m54a43 ?_
  refine step (a := 40) m54a42 ?_
  refine step (a := 39) m54a41 ?_
  refine step (a := 38) m54a40 ?_
  refine step (a := 37) m54a39 ?_
  refine step (a := 36) m54a38 ?_
  refine step (a := 35) m54a37 ?_
  refine step (a := 34) m54a36 ?_
  refine step (a := 33) m54a35 ?_
  refine step (a := 32) m54a34 ?_
  refine step (a := 31) m54a33 ?_
  refine step (a := 30) m54a32 ?_
  refine step (a := 29) m54a31 ?_
  refine step (a := 28) m54a30 ?_
  refine step (a := 27) m54a29 ?_
  refine step (a := 26) m54a28 ?_
  refine step (a := 25) m54a27 ?_
  refine step (a := 24) m54a26 ?_
  refine step (a := 23) m54a25 ?_
  refine step (a := 22) m54a24 ?_
  refine step (a := 21) m54a23 ?_
  refine step (a := 20) m54a22 ?_
  refine step (a := 19) m54a21 ?_
  refine step (a := 18) m54a20 ?_
  refine step (a := 17) m54a19 ?_
  refine step (a := 16) m54a18 ?_
  refine step (a := 15) m54a17 ?_
  refine step (a := 14) m54a16 ?_
  refine step (a := 13) m54a15 ?_
  refine step (a := 12) m54a14 ?_
  refine step (a := 11) m54a13 ?_
  refine step (a := 10) m54a12 ?_
  refine step (a := 9) m54a11 ?_
  refine step (a := 8) m54a10 ?_
  refine step (a := 7) m54a9 ?_
  refine step (a := 6) m54a8 ?_
  refine step (a := 5) m54a7 ?_
  refine step (a := 4) m54a6 ?_
  refine step (a := 3) m54a5 ?_
  refine step (a := 2) m54a4 ?_
  refine step (a := 1) m54a3 ?_
  refine step (a := 0) m54a2 ?_
  rfl

private theorem m55a2 : checkFirst 55 1 2 = true := by decide +kernel
private theorem m55a3 : checkFirst 55 1 3 = true := by decide +kernel
private theorem m55a4 : checkFirst 55 1 4 = true := by decide +kernel
private theorem m55a5 : checkFirst 55 1 5 = true := by decide +kernel
private theorem m55a6 : checkFirst 55 1 6 = true := by decide +kernel
private theorem m55a7 : checkFirst 55 1 7 = true := by decide +kernel
private theorem m55a8 : checkFirst 55 1 8 = true := by decide +kernel
private theorem m55a9 : checkFirst 55 1 9 = true := by decide +kernel
private theorem m55a10 : checkFirst 55 1 10 = true := by decide +kernel
private theorem m55a11 : checkFirst 55 1 11 = true := by decide +kernel
private theorem m55a12 : checkFirst 55 1 12 = true := by decide +kernel
private theorem m55a13 : checkFirst 55 1 13 = true := by decide +kernel
private theorem m55a14 : checkFirst 55 1 14 = true := by decide +kernel
private theorem m55a15 : checkFirst 55 1 15 = true := by decide +kernel
private theorem m55a16 : checkFirst 55 1 16 = true := by decide +kernel
private theorem m55a17 : checkFirst 55 1 17 = true := by decide +kernel
private theorem m55a18 : checkFirst 55 1 18 = true := by decide +kernel
private theorem m55a19 : checkFirst 55 1 19 = true := by decide +kernel
private theorem m55a20 : checkFirst 55 1 20 = true := by decide +kernel
private theorem m55a21 : checkFirst 55 1 21 = true := by decide +kernel
private theorem m55a22 : checkFirst 55 1 22 = true := by decide +kernel
private theorem m55a23 : checkFirst 55 1 23 = true := by decide +kernel
private theorem m55a24 : checkFirst 55 1 24 = true := by decide +kernel
private theorem m55a25 : checkFirst 55 1 25 = true := by decide +kernel
private theorem m55a26 : checkFirst 55 1 26 = true := by decide +kernel
private theorem m55a27 : checkFirst 55 1 27 = true := by decide +kernel
private theorem m55a28 : checkFirst 55 1 28 = true := by decide +kernel
private theorem m55a29 : checkFirst 55 1 29 = true := by decide +kernel
private theorem m55a30 : checkFirst 55 1 30 = true := by decide +kernel
private theorem m55a31 : checkFirst 55 1 31 = true := by decide +kernel
private theorem m55a32 : checkFirst 55 1 32 = true := by decide +kernel
private theorem m55a33 : checkFirst 55 1 33 = true := by decide +kernel
private theorem m55a34 : checkFirst 55 1 34 = true := by decide +kernel
private theorem m55a35 : checkFirst 55 1 35 = true := by decide +kernel
private theorem m55a36 : checkFirst 55 1 36 = true := by decide +kernel
private theorem m55a37 : checkFirst 55 1 37 = true := by decide +kernel
private theorem m55a38 : checkFirst 55 1 38 = true := by decide +kernel
private theorem m55a39 : checkFirst 55 1 39 = true := by decide +kernel
private theorem m55a40 : checkFirst 55 1 40 = true := by decide +kernel
private theorem m55a41 : checkFirst 55 1 41 = true := by decide +kernel
private theorem m55a42 : checkFirst 55 1 42 = true := by decide +kernel
private theorem m55a43 : checkFirst 55 1 43 = true := by decide +kernel
private theorem m55a44 : checkFirst 55 1 44 = true := by decide +kernel
private theorem m55a45 : checkFirst 55 1 45 = true := by decide +kernel
private theorem m55a46 : checkFirst 55 1 46 = true := by decide +kernel
private theorem m55a47 : checkFirst 55 1 47 = true := by decide +kernel
private theorem m55a48 : checkFirst 55 1 48 = true := by decide +kernel
private theorem m55a49 : checkFirst 55 1 49 = true := by decide +kernel
private theorem m55a50 : checkFirst 55 1 50 = true := by decide +kernel
private theorem m55a51 : checkFirst 55 1 51 = true := by decide +kernel
private theorem m55a52 : checkFirst 55 1 52 = true := by decide +kernel
private theorem m55a53 : checkFirst 55 1 53 = true := by decide +kernel
private theorem m55a54 : checkFirst 55 1 54 = true := by decide +kernel

private theorem m55rest : other 55 = true := by decide +kernel

theorem m55 : tested 55 = true := by
  refine combine ?_ m55rest
  refine step (a := 52) m55a54 ?_
  refine step (a := 51) m55a53 ?_
  refine step (a := 50) m55a52 ?_
  refine step (a := 49) m55a51 ?_
  refine step (a := 48) m55a50 ?_
  refine step (a := 47) m55a49 ?_
  refine step (a := 46) m55a48 ?_
  refine step (a := 45) m55a47 ?_
  refine step (a := 44) m55a46 ?_
  refine step (a := 43) m55a45 ?_
  refine step (a := 42) m55a44 ?_
  refine step (a := 41) m55a43 ?_
  refine step (a := 40) m55a42 ?_
  refine step (a := 39) m55a41 ?_
  refine step (a := 38) m55a40 ?_
  refine step (a := 37) m55a39 ?_
  refine step (a := 36) m55a38 ?_
  refine step (a := 35) m55a37 ?_
  refine step (a := 34) m55a36 ?_
  refine step (a := 33) m55a35 ?_
  refine step (a := 32) m55a34 ?_
  refine step (a := 31) m55a33 ?_
  refine step (a := 30) m55a32 ?_
  refine step (a := 29) m55a31 ?_
  refine step (a := 28) m55a30 ?_
  refine step (a := 27) m55a29 ?_
  refine step (a := 26) m55a28 ?_
  refine step (a := 25) m55a27 ?_
  refine step (a := 24) m55a26 ?_
  refine step (a := 23) m55a25 ?_
  refine step (a := 22) m55a24 ?_
  refine step (a := 21) m55a23 ?_
  refine step (a := 20) m55a22 ?_
  refine step (a := 19) m55a21 ?_
  refine step (a := 18) m55a20 ?_
  refine step (a := 17) m55a19 ?_
  refine step (a := 16) m55a18 ?_
  refine step (a := 15) m55a17 ?_
  refine step (a := 14) m55a16 ?_
  refine step (a := 13) m55a15 ?_
  refine step (a := 12) m55a14 ?_
  refine step (a := 11) m55a13 ?_
  refine step (a := 10) m55a12 ?_
  refine step (a := 9) m55a11 ?_
  refine step (a := 8) m55a10 ?_
  refine step (a := 7) m55a9 ?_
  refine step (a := 6) m55a8 ?_
  refine step (a := 5) m55a7 ?_
  refine step (a := 4) m55a6 ?_
  refine step (a := 3) m55a5 ?_
  refine step (a := 2) m55a4 ?_
  refine step (a := 1) m55a3 ?_
  refine step (a := 0) m55a2 ?_
  rfl

private theorem m56a2 : checkFirst 56 1 2 = true := by decide +kernel
private theorem m56a3 : checkFirst 56 1 3 = true := by decide +kernel
private theorem m56a4 : checkFirst 56 1 4 = true := by decide +kernel
private theorem m56a5 : checkFirst 56 1 5 = true := by decide +kernel
private theorem m56a6 : checkFirst 56 1 6 = true := by decide +kernel
private theorem m56a7 : checkFirst 56 1 7 = true := by decide +kernel
private theorem m56a8 : checkFirst 56 1 8 = true := by decide +kernel
private theorem m56a9 : checkFirst 56 1 9 = true := by decide +kernel
private theorem m56a10 : checkFirst 56 1 10 = true := by decide +kernel
private theorem m56a11 : checkFirst 56 1 11 = true := by decide +kernel
private theorem m56a12 : checkFirst 56 1 12 = true := by decide +kernel
private theorem m56a13 : checkFirst 56 1 13 = true := by decide +kernel
private theorem m56a14 : checkFirst 56 1 14 = true := by decide +kernel
private theorem m56a15 : checkFirst 56 1 15 = true := by decide +kernel
private theorem m56a16 : checkFirst 56 1 16 = true := by decide +kernel
private theorem m56a17 : checkFirst 56 1 17 = true := by decide +kernel
private theorem m56a18 : checkFirst 56 1 18 = true := by decide +kernel
private theorem m56a19 : checkFirst 56 1 19 = true := by decide +kernel
private theorem m56a20 : checkFirst 56 1 20 = true := by decide +kernel
private theorem m56a21 : checkFirst 56 1 21 = true := by decide +kernel
private theorem m56a22 : checkFirst 56 1 22 = true := by decide +kernel
private theorem m56a23 : checkFirst 56 1 23 = true := by decide +kernel
private theorem m56a24 : checkFirst 56 1 24 = true := by decide +kernel
private theorem m56a25 : checkFirst 56 1 25 = true := by decide +kernel
private theorem m56a26 : checkFirst 56 1 26 = true := by decide +kernel
private theorem m56a27 : checkFirst 56 1 27 = true := by decide +kernel
private theorem m56a28 : checkFirst 56 1 28 = true := by decide +kernel
private theorem m56a29 : checkFirst 56 1 29 = true := by decide +kernel
private theorem m56a30 : checkFirst 56 1 30 = true := by decide +kernel
private theorem m56a31 : checkFirst 56 1 31 = true := by decide +kernel
private theorem m56a32 : checkFirst 56 1 32 = true := by decide +kernel
private theorem m56a33 : checkFirst 56 1 33 = true := by decide +kernel
private theorem m56a34 : checkFirst 56 1 34 = true := by decide +kernel
private theorem m56a35 : checkFirst 56 1 35 = true := by decide +kernel
private theorem m56a36 : checkFirst 56 1 36 = true := by decide +kernel
private theorem m56a37 : checkFirst 56 1 37 = true := by decide +kernel
private theorem m56a38 : checkFirst 56 1 38 = true := by decide +kernel
private theorem m56a39 : checkFirst 56 1 39 = true := by decide +kernel
private theorem m56a40 : checkFirst 56 1 40 = true := by decide +kernel
private theorem m56a41 : checkFirst 56 1 41 = true := by decide +kernel
private theorem m56a42 : checkFirst 56 1 42 = true := by decide +kernel
private theorem m56a43 : checkFirst 56 1 43 = true := by decide +kernel
private theorem m56a44 : checkFirst 56 1 44 = true := by decide +kernel
private theorem m56a45 : checkFirst 56 1 45 = true := by decide +kernel
private theorem m56a46 : checkFirst 56 1 46 = true := by decide +kernel
private theorem m56a47 : checkFirst 56 1 47 = true := by decide +kernel
private theorem m56a48 : checkFirst 56 1 48 = true := by decide +kernel
private theorem m56a49 : checkFirst 56 1 49 = true := by decide +kernel
private theorem m56a50 : checkFirst 56 1 50 = true := by decide +kernel
private theorem m56a51 : checkFirst 56 1 51 = true := by decide +kernel
private theorem m56a52 : checkFirst 56 1 52 = true := by decide +kernel
private theorem m56a53 : checkFirst 56 1 53 = true := by decide +kernel
private theorem m56a54 : checkFirst 56 1 54 = true := by decide +kernel
private theorem m56a55 : checkFirst 56 1 55 = true := by decide +kernel

private theorem m56rest : other 56 = true := by decide +kernel

theorem m56 : tested 56 = true := by
  refine combine ?_ m56rest
  refine step (a := 53) m56a55 ?_
  refine step (a := 52) m56a54 ?_
  refine step (a := 51) m56a53 ?_
  refine step (a := 50) m56a52 ?_
  refine step (a := 49) m56a51 ?_
  refine step (a := 48) m56a50 ?_
  refine step (a := 47) m56a49 ?_
  refine step (a := 46) m56a48 ?_
  refine step (a := 45) m56a47 ?_
  refine step (a := 44) m56a46 ?_
  refine step (a := 43) m56a45 ?_
  refine step (a := 42) m56a44 ?_
  refine step (a := 41) m56a43 ?_
  refine step (a := 40) m56a42 ?_
  refine step (a := 39) m56a41 ?_
  refine step (a := 38) m56a40 ?_
  refine step (a := 37) m56a39 ?_
  refine step (a := 36) m56a38 ?_
  refine step (a := 35) m56a37 ?_
  refine step (a := 34) m56a36 ?_
  refine step (a := 33) m56a35 ?_
  refine step (a := 32) m56a34 ?_
  refine step (a := 31) m56a33 ?_
  refine step (a := 30) m56a32 ?_
  refine step (a := 29) m56a31 ?_
  refine step (a := 28) m56a30 ?_
  refine step (a := 27) m56a29 ?_
  refine step (a := 26) m56a28 ?_
  refine step (a := 25) m56a27 ?_
  refine step (a := 24) m56a26 ?_
  refine step (a := 23) m56a25 ?_
  refine step (a := 22) m56a24 ?_
  refine step (a := 21) m56a23 ?_
  refine step (a := 20) m56a22 ?_
  refine step (a := 19) m56a21 ?_
  refine step (a := 18) m56a20 ?_
  refine step (a := 17) m56a19 ?_
  refine step (a := 16) m56a18 ?_
  refine step (a := 15) m56a17 ?_
  refine step (a := 14) m56a16 ?_
  refine step (a := 13) m56a15 ?_
  refine step (a := 12) m56a14 ?_
  refine step (a := 11) m56a13 ?_
  refine step (a := 10) m56a12 ?_
  refine step (a := 9) m56a11 ?_
  refine step (a := 8) m56a10 ?_
  refine step (a := 7) m56a9 ?_
  refine step (a := 6) m56a8 ?_
  refine step (a := 5) m56a7 ?_
  refine step (a := 4) m56a6 ?_
  refine step (a := 3) m56a5 ?_
  refine step (a := 2) m56a4 ?_
  refine step (a := 1) m56a3 ?_
  refine step (a := 0) m56a2 ?_
  rfl

end Wilf.Six.Sumset
