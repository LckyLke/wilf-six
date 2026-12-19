module

public import Wilf.Six.Sumset.Scan

/-! Each declaration checks a slice small enough for kernel reduction. -/

@[expose] public section
namespace Wilf.Six.Sumset

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

private theorem m51a2 : checkFirst 51 1 2 = true := by decide +kernel
private theorem m51a3 : checkFirst 51 1 3 = true := by decide +kernel
private theorem m51a4 : checkFirst 51 1 4 = true := by decide +kernel
private theorem m51a5 : checkFirst 51 1 5 = true := by decide +kernel
private theorem m51a6 : checkFirst 51 1 6 = true := by decide +kernel
private theorem m51a7 : checkFirst 51 1 7 = true := by decide +kernel
private theorem m51a8 : checkFirst 51 1 8 = true := by decide +kernel
private theorem m51a9 : checkFirst 51 1 9 = true := by decide +kernel
private theorem m51a10 : checkFirst 51 1 10 = true := by decide +kernel
private theorem m51a11 : checkFirst 51 1 11 = true := by decide +kernel
private theorem m51a12 : checkFirst 51 1 12 = true := by decide +kernel
private theorem m51a13 : checkFirst 51 1 13 = true := by decide +kernel
private theorem m51a14 : checkFirst 51 1 14 = true := by decide +kernel
private theorem m51a15 : checkFirst 51 1 15 = true := by decide +kernel
private theorem m51a16 : checkFirst 51 1 16 = true := by decide +kernel
private theorem m51a17 : checkFirst 51 1 17 = true := by decide +kernel
private theorem m51a18 : checkFirst 51 1 18 = true := by decide +kernel
private theorem m51a19 : checkFirst 51 1 19 = true := by decide +kernel
private theorem m51a20 : checkFirst 51 1 20 = true := by decide +kernel
private theorem m51a21 : checkFirst 51 1 21 = true := by decide +kernel
private theorem m51a22 : checkFirst 51 1 22 = true := by decide +kernel
private theorem m51a23 : checkFirst 51 1 23 = true := by decide +kernel
private theorem m51a24 : checkFirst 51 1 24 = true := by decide +kernel
private theorem m51a25 : checkFirst 51 1 25 = true := by decide +kernel
private theorem m51a26 : checkFirst 51 1 26 = true := by decide +kernel
private theorem m51a27 : checkFirst 51 1 27 = true := by decide +kernel
private theorem m51a28 : checkFirst 51 1 28 = true := by decide +kernel
private theorem m51a29 : checkFirst 51 1 29 = true := by decide +kernel
private theorem m51a30 : checkFirst 51 1 30 = true := by decide +kernel
private theorem m51a31 : checkFirst 51 1 31 = true := by decide +kernel
private theorem m51a32 : checkFirst 51 1 32 = true := by decide +kernel
private theorem m51a33 : checkFirst 51 1 33 = true := by decide +kernel
private theorem m51a34 : checkFirst 51 1 34 = true := by decide +kernel
private theorem m51a35 : checkFirst 51 1 35 = true := by decide +kernel
private theorem m51a36 : checkFirst 51 1 36 = true := by decide +kernel
private theorem m51a37 : checkFirst 51 1 37 = true := by decide +kernel
private theorem m51a38 : checkFirst 51 1 38 = true := by decide +kernel
private theorem m51a39 : checkFirst 51 1 39 = true := by decide +kernel
private theorem m51a40 : checkFirst 51 1 40 = true := by decide +kernel
private theorem m51a41 : checkFirst 51 1 41 = true := by decide +kernel
private theorem m51a42 : checkFirst 51 1 42 = true := by decide +kernel
private theorem m51a43 : checkFirst 51 1 43 = true := by decide +kernel
private theorem m51a44 : checkFirst 51 1 44 = true := by decide +kernel
private theorem m51a45 : checkFirst 51 1 45 = true := by decide +kernel
private theorem m51a46 : checkFirst 51 1 46 = true := by decide +kernel
private theorem m51a47 : checkFirst 51 1 47 = true := by decide +kernel
private theorem m51a48 : checkFirst 51 1 48 = true := by decide +kernel
private theorem m51a49 : checkFirst 51 1 49 = true := by decide +kernel
private theorem m51a50 : checkFirst 51 1 50 = true := by decide +kernel

private theorem m51rest : other 51 = true := by decide +kernel

theorem m51 : tested 51 = true := by
  refine combine ?_ m51rest
  refine step (a := 48) m51a50 ?_
  refine step (a := 47) m51a49 ?_
  refine step (a := 46) m51a48 ?_
  refine step (a := 45) m51a47 ?_
  refine step (a := 44) m51a46 ?_
  refine step (a := 43) m51a45 ?_
  refine step (a := 42) m51a44 ?_
  refine step (a := 41) m51a43 ?_
  refine step (a := 40) m51a42 ?_
  refine step (a := 39) m51a41 ?_
  refine step (a := 38) m51a40 ?_
  refine step (a := 37) m51a39 ?_
  refine step (a := 36) m51a38 ?_
  refine step (a := 35) m51a37 ?_
  refine step (a := 34) m51a36 ?_
  refine step (a := 33) m51a35 ?_
  refine step (a := 32) m51a34 ?_
  refine step (a := 31) m51a33 ?_
  refine step (a := 30) m51a32 ?_
  refine step (a := 29) m51a31 ?_
  refine step (a := 28) m51a30 ?_
  refine step (a := 27) m51a29 ?_
  refine step (a := 26) m51a28 ?_
  refine step (a := 25) m51a27 ?_
  refine step (a := 24) m51a26 ?_
  refine step (a := 23) m51a25 ?_
  refine step (a := 22) m51a24 ?_
  refine step (a := 21) m51a23 ?_
  refine step (a := 20) m51a22 ?_
  refine step (a := 19) m51a21 ?_
  refine step (a := 18) m51a20 ?_
  refine step (a := 17) m51a19 ?_
  refine step (a := 16) m51a18 ?_
  refine step (a := 15) m51a17 ?_
  refine step (a := 14) m51a16 ?_
  refine step (a := 13) m51a15 ?_
  refine step (a := 12) m51a14 ?_
  refine step (a := 11) m51a13 ?_
  refine step (a := 10) m51a12 ?_
  refine step (a := 9) m51a11 ?_
  refine step (a := 8) m51a10 ?_
  refine step (a := 7) m51a9 ?_
  refine step (a := 6) m51a8 ?_
  refine step (a := 5) m51a7 ?_
  refine step (a := 4) m51a6 ?_
  refine step (a := 3) m51a5 ?_
  refine step (a := 2) m51a4 ?_
  refine step (a := 1) m51a3 ?_
  refine step (a := 0) m51a2 ?_
  rfl

private theorem m52a2 : checkFirst 52 1 2 = true := by decide +kernel
private theorem m52a3 : checkFirst 52 1 3 = true := by decide +kernel
private theorem m52a4 : checkFirst 52 1 4 = true := by decide +kernel
private theorem m52a5 : checkFirst 52 1 5 = true := by decide +kernel
private theorem m52a6 : checkFirst 52 1 6 = true := by decide +kernel
private theorem m52a7 : checkFirst 52 1 7 = true := by decide +kernel
private theorem m52a8 : checkFirst 52 1 8 = true := by decide +kernel
private theorem m52a9 : checkFirst 52 1 9 = true := by decide +kernel
private theorem m52a10 : checkFirst 52 1 10 = true := by decide +kernel
private theorem m52a11 : checkFirst 52 1 11 = true := by decide +kernel
private theorem m52a12 : checkFirst 52 1 12 = true := by decide +kernel
private theorem m52a13 : checkFirst 52 1 13 = true := by decide +kernel
private theorem m52a14 : checkFirst 52 1 14 = true := by decide +kernel
private theorem m52a15 : checkFirst 52 1 15 = true := by decide +kernel
private theorem m52a16 : checkFirst 52 1 16 = true := by decide +kernel
private theorem m52a17 : checkFirst 52 1 17 = true := by decide +kernel
private theorem m52a18 : checkFirst 52 1 18 = true := by decide +kernel
private theorem m52a19 : checkFirst 52 1 19 = true := by decide +kernel
private theorem m52a20 : checkFirst 52 1 20 = true := by decide +kernel
private theorem m52a21 : checkFirst 52 1 21 = true := by decide +kernel
private theorem m52a22 : checkFirst 52 1 22 = true := by decide +kernel
private theorem m52a23 : checkFirst 52 1 23 = true := by decide +kernel
private theorem m52a24 : checkFirst 52 1 24 = true := by decide +kernel
private theorem m52a25 : checkFirst 52 1 25 = true := by decide +kernel
private theorem m52a26 : checkFirst 52 1 26 = true := by decide +kernel
private theorem m52a27 : checkFirst 52 1 27 = true := by decide +kernel
private theorem m52a28 : checkFirst 52 1 28 = true := by decide +kernel
private theorem m52a29 : checkFirst 52 1 29 = true := by decide +kernel
private theorem m52a30 : checkFirst 52 1 30 = true := by decide +kernel
private theorem m52a31 : checkFirst 52 1 31 = true := by decide +kernel
private theorem m52a32 : checkFirst 52 1 32 = true := by decide +kernel
private theorem m52a33 : checkFirst 52 1 33 = true := by decide +kernel
private theorem m52a34 : checkFirst 52 1 34 = true := by decide +kernel
private theorem m52a35 : checkFirst 52 1 35 = true := by decide +kernel
private theorem m52a36 : checkFirst 52 1 36 = true := by decide +kernel
private theorem m52a37 : checkFirst 52 1 37 = true := by decide +kernel
private theorem m52a38 : checkFirst 52 1 38 = true := by decide +kernel
private theorem m52a39 : checkFirst 52 1 39 = true := by decide +kernel
private theorem m52a40 : checkFirst 52 1 40 = true := by decide +kernel
private theorem m52a41 : checkFirst 52 1 41 = true := by decide +kernel
private theorem m52a42 : checkFirst 52 1 42 = true := by decide +kernel
private theorem m52a43 : checkFirst 52 1 43 = true := by decide +kernel
private theorem m52a44 : checkFirst 52 1 44 = true := by decide +kernel
private theorem m52a45 : checkFirst 52 1 45 = true := by decide +kernel
private theorem m52a46 : checkFirst 52 1 46 = true := by decide +kernel
private theorem m52a47 : checkFirst 52 1 47 = true := by decide +kernel
private theorem m52a48 : checkFirst 52 1 48 = true := by decide +kernel
private theorem m52a49 : checkFirst 52 1 49 = true := by decide +kernel
private theorem m52a50 : checkFirst 52 1 50 = true := by decide +kernel
private theorem m52a51 : checkFirst 52 1 51 = true := by decide +kernel

private theorem m52rest : other 52 = true := by decide +kernel

theorem m52 : tested 52 = true := by
  refine combine ?_ m52rest
  refine step (a := 49) m52a51 ?_
  refine step (a := 48) m52a50 ?_
  refine step (a := 47) m52a49 ?_
  refine step (a := 46) m52a48 ?_
  refine step (a := 45) m52a47 ?_
  refine step (a := 44) m52a46 ?_
  refine step (a := 43) m52a45 ?_
  refine step (a := 42) m52a44 ?_
  refine step (a := 41) m52a43 ?_
  refine step (a := 40) m52a42 ?_
  refine step (a := 39) m52a41 ?_
  refine step (a := 38) m52a40 ?_
  refine step (a := 37) m52a39 ?_
  refine step (a := 36) m52a38 ?_
  refine step (a := 35) m52a37 ?_
  refine step (a := 34) m52a36 ?_
  refine step (a := 33) m52a35 ?_
  refine step (a := 32) m52a34 ?_
  refine step (a := 31) m52a33 ?_
  refine step (a := 30) m52a32 ?_
  refine step (a := 29) m52a31 ?_
  refine step (a := 28) m52a30 ?_
  refine step (a := 27) m52a29 ?_
  refine step (a := 26) m52a28 ?_
  refine step (a := 25) m52a27 ?_
  refine step (a := 24) m52a26 ?_
  refine step (a := 23) m52a25 ?_
  refine step (a := 22) m52a24 ?_
  refine step (a := 21) m52a23 ?_
  refine step (a := 20) m52a22 ?_
  refine step (a := 19) m52a21 ?_
  refine step (a := 18) m52a20 ?_
  refine step (a := 17) m52a19 ?_
  refine step (a := 16) m52a18 ?_
  refine step (a := 15) m52a17 ?_
  refine step (a := 14) m52a16 ?_
  refine step (a := 13) m52a15 ?_
  refine step (a := 12) m52a14 ?_
  refine step (a := 11) m52a13 ?_
  refine step (a := 10) m52a12 ?_
  refine step (a := 9) m52a11 ?_
  refine step (a := 8) m52a10 ?_
  refine step (a := 7) m52a9 ?_
  refine step (a := 6) m52a8 ?_
  refine step (a := 5) m52a7 ?_
  refine step (a := 4) m52a6 ?_
  refine step (a := 3) m52a5 ?_
  refine step (a := 2) m52a4 ?_
  refine step (a := 1) m52a3 ?_
  refine step (a := 0) m52a2 ?_
  rfl

private theorem m53a2 : checkFirst 53 1 2 = true := by decide +kernel
private theorem m53a3 : checkFirst 53 1 3 = true := by decide +kernel
private theorem m53a4 : checkFirst 53 1 4 = true := by decide +kernel
private theorem m53a5 : checkFirst 53 1 5 = true := by decide +kernel
private theorem m53a6 : checkFirst 53 1 6 = true := by decide +kernel
private theorem m53a7 : checkFirst 53 1 7 = true := by decide +kernel
private theorem m53a8 : checkFirst 53 1 8 = true := by decide +kernel
private theorem m53a9 : checkFirst 53 1 9 = true := by decide +kernel
private theorem m53a10 : checkFirst 53 1 10 = true := by decide +kernel
private theorem m53a11 : checkFirst 53 1 11 = true := by decide +kernel
private theorem m53a12 : checkFirst 53 1 12 = true := by decide +kernel
private theorem m53a13 : checkFirst 53 1 13 = true := by decide +kernel
private theorem m53a14 : checkFirst 53 1 14 = true := by decide +kernel
private theorem m53a15 : checkFirst 53 1 15 = true := by decide +kernel
private theorem m53a16 : checkFirst 53 1 16 = true := by decide +kernel
private theorem m53a17 : checkFirst 53 1 17 = true := by decide +kernel
private theorem m53a18 : checkFirst 53 1 18 = true := by decide +kernel
private theorem m53a19 : checkFirst 53 1 19 = true := by decide +kernel
private theorem m53a20 : checkFirst 53 1 20 = true := by decide +kernel
private theorem m53a21 : checkFirst 53 1 21 = true := by decide +kernel
private theorem m53a22 : checkFirst 53 1 22 = true := by decide +kernel
private theorem m53a23 : checkFirst 53 1 23 = true := by decide +kernel
private theorem m53a24 : checkFirst 53 1 24 = true := by decide +kernel
private theorem m53a25 : checkFirst 53 1 25 = true := by decide +kernel
private theorem m53a26 : checkFirst 53 1 26 = true := by decide +kernel
private theorem m53a27 : checkFirst 53 1 27 = true := by decide +kernel
private theorem m53a28 : checkFirst 53 1 28 = true := by decide +kernel
private theorem m53a29 : checkFirst 53 1 29 = true := by decide +kernel
private theorem m53a30 : checkFirst 53 1 30 = true := by decide +kernel
private theorem m53a31 : checkFirst 53 1 31 = true := by decide +kernel
private theorem m53a32 : checkFirst 53 1 32 = true := by decide +kernel
private theorem m53a33 : checkFirst 53 1 33 = true := by decide +kernel
private theorem m53a34 : checkFirst 53 1 34 = true := by decide +kernel
private theorem m53a35 : checkFirst 53 1 35 = true := by decide +kernel
private theorem m53a36 : checkFirst 53 1 36 = true := by decide +kernel
private theorem m53a37 : checkFirst 53 1 37 = true := by decide +kernel
private theorem m53a38 : checkFirst 53 1 38 = true := by decide +kernel
private theorem m53a39 : checkFirst 53 1 39 = true := by decide +kernel
private theorem m53a40 : checkFirst 53 1 40 = true := by decide +kernel
private theorem m53a41 : checkFirst 53 1 41 = true := by decide +kernel
private theorem m53a42 : checkFirst 53 1 42 = true := by decide +kernel
private theorem m53a43 : checkFirst 53 1 43 = true := by decide +kernel
private theorem m53a44 : checkFirst 53 1 44 = true := by decide +kernel
private theorem m53a45 : checkFirst 53 1 45 = true := by decide +kernel
private theorem m53a46 : checkFirst 53 1 46 = true := by decide +kernel
private theorem m53a47 : checkFirst 53 1 47 = true := by decide +kernel
private theorem m53a48 : checkFirst 53 1 48 = true := by decide +kernel
private theorem m53a49 : checkFirst 53 1 49 = true := by decide +kernel
private theorem m53a50 : checkFirst 53 1 50 = true := by decide +kernel
private theorem m53a51 : checkFirst 53 1 51 = true := by decide +kernel
private theorem m53a52 : checkFirst 53 1 52 = true := by decide +kernel

private theorem m53rest : other 53 = true := by decide +kernel

theorem m53 : tested 53 = true := by
  refine combine ?_ m53rest
  refine step (a := 50) m53a52 ?_
  refine step (a := 49) m53a51 ?_
  refine step (a := 48) m53a50 ?_
  refine step (a := 47) m53a49 ?_
  refine step (a := 46) m53a48 ?_
  refine step (a := 45) m53a47 ?_
  refine step (a := 44) m53a46 ?_
  refine step (a := 43) m53a45 ?_
  refine step (a := 42) m53a44 ?_
  refine step (a := 41) m53a43 ?_
  refine step (a := 40) m53a42 ?_
  refine step (a := 39) m53a41 ?_
  refine step (a := 38) m53a40 ?_
  refine step (a := 37) m53a39 ?_
  refine step (a := 36) m53a38 ?_
  refine step (a := 35) m53a37 ?_
  refine step (a := 34) m53a36 ?_
  refine step (a := 33) m53a35 ?_
  refine step (a := 32) m53a34 ?_
  refine step (a := 31) m53a33 ?_
  refine step (a := 30) m53a32 ?_
  refine step (a := 29) m53a31 ?_
  refine step (a := 28) m53a30 ?_
  refine step (a := 27) m53a29 ?_
  refine step (a := 26) m53a28 ?_
  refine step (a := 25) m53a27 ?_
  refine step (a := 24) m53a26 ?_
  refine step (a := 23) m53a25 ?_
  refine step (a := 22) m53a24 ?_
  refine step (a := 21) m53a23 ?_
  refine step (a := 20) m53a22 ?_
  refine step (a := 19) m53a21 ?_
  refine step (a := 18) m53a20 ?_
  refine step (a := 17) m53a19 ?_
  refine step (a := 16) m53a18 ?_
  refine step (a := 15) m53a17 ?_
  refine step (a := 14) m53a16 ?_
  refine step (a := 13) m53a15 ?_
  refine step (a := 12) m53a14 ?_
  refine step (a := 11) m53a13 ?_
  refine step (a := 10) m53a12 ?_
  refine step (a := 9) m53a11 ?_
  refine step (a := 8) m53a10 ?_
  refine step (a := 7) m53a9 ?_
  refine step (a := 6) m53a8 ?_
  refine step (a := 5) m53a7 ?_
  refine step (a := 4) m53a6 ?_
  refine step (a := 3) m53a5 ?_
  refine step (a := 2) m53a4 ?_
  refine step (a := 1) m53a3 ?_
  refine step (a := 0) m53a2 ?_
  rfl

end Wilf.Six.Sumset
