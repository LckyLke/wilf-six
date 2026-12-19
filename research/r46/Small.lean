module

public import Wilf.ThreeE
@[expose] public section

namespace Wilf.NumSgp

theorem wilf_six_small (S : NumSgp) (he : S.embDim = 6) (hm : S.mult ≤ 18) :
    S.WilfIneq := by
  apply S.wilf_of_mult_le_three_mul
  omega

end Wilf.NumSgp
#print axioms Wilf.NumSgp.wilf_six_small
