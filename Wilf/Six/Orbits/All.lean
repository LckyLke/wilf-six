module

public import Wilf.Six.Orbits.Windows

/-! Complete coverage of the required interval and light-letter choices. -/

@[expose] public section
open Finset
namespace Wilf.Six.Orbits
open Sumset

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

private theorem run0 : loop 0 16 cover = true := by decide +kernel
private theorem run16 : loop 16 16 cover = true := by decide +kernel
private theorem run32 : loop 32 16 cover = true := by decide +kernel
private theorem run48 : loop 48 16 cover = true := by decide +kernel
private theorem run64 : loop 64 16 cover = true := by decide +kernel
private theorem run80 : loop 80 16 cover = true := by decide +kernel
private theorem run96 : loop 96 16 cover = true := by decide +kernel
private theorem run112 : loop 112 16 cover = true := by decide +kernel
private theorem run128 : loop 128 16 cover = true := by decide +kernel
private theorem run144 : loop 144 16 cover = true := by decide +kernel
private theorem run160 : loop 160 16 cover = true := by decide +kernel
private theorem run176 : loop 176 16 cover = true := by decide +kernel
private theorem run192 : loop 192 16 cover = true := by decide +kernel
private theorem run208 : loop 208 16 cover = true := by decide +kernel
private theorem run224 : loop 224 16 cover = true := by decide +kernel
private theorem run240 : loop 240 16 cover = true := by decide +kernel

theorem coverage {k : ℕ} (hk : k ∈ representatives) : cover k = true := by
  have hh := mem_range.mp (mem_filter.mp hk).1
  by_cases h0 : k < 16
  · exact loop_ok run0 (by omega) (by omega)
  by_cases h16 : k < 32
  · exact loop_ok run16 (by omega) (by omega)
  by_cases h32 : k < 48
  · exact loop_ok run32 (by omega) (by omega)
  by_cases h48 : k < 64
  · exact loop_ok run48 (by omega) (by omega)
  by_cases h64 : k < 80
  · exact loop_ok run64 (by omega) (by omega)
  by_cases h80 : k < 96
  · exact loop_ok run80 (by omega) (by omega)
  by_cases h96 : k < 112
  · exact loop_ok run96 (by omega) (by omega)
  by_cases h112 : k < 128
  · exact loop_ok run112 (by omega) (by omega)
  by_cases h128 : k < 144
  · exact loop_ok run128 (by omega) (by omega)
  by_cases h144 : k < 160
  · exact loop_ok run144 (by omega) (by omega)
  by_cases h160 : k < 176
  · exact loop_ok run160 (by omega) (by omega)
  by_cases h176 : k < 192
  · exact loop_ok run176 (by omega) (by omega)
  by_cases h192 : k < 208
  · exact loop_ok run192 (by omega) (by omega)
  by_cases h208 : k < 224
  · exact loop_ok run208 (by omega) (by omega)
  by_cases h224 : k < 240
  · exact loop_ok run224 (by omega) (by omega)
  exact loop_ok run240 (by omega) (by omega)

end Wilf.Six.Orbits
