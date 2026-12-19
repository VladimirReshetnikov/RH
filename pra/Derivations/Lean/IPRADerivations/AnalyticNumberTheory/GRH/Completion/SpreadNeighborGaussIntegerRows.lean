import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussOrbitBounds

/-! Clear the common denominator W² in the cycle. The real and
imaginary coordinates share an offset, so only three natural
accumulators are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code re im eval_re_code eval_im_code)
open GaussianRationalHorner (represents represents_congr represents_rescale subst_represents)
open GaussianRootAlgebra (equal_of_values re_scale im_scale)
open SpreadNeighborSeries (cycleBody cycle_at orbitData)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def imaginary (Q W : PTm 1) := weighted W (imagBody Q W)
def signed (p r m : PTm n) := code ⟨p,m⟩ ⟨r,m⟩
ipra_subst signed [ComplexLogarithmRemainder.code]

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem signed_real (p r m : PTm n) : ZT.toZ Γ (re (signed p r m)) = 𝔞(p)-𝔞(m) := by
  rw [signed,eval_re_code]
  rfl

theorem signed_imag (p r m : PTm n) : ZT.toZ Γ (im (signed p r m)) = 𝔞(r)-𝔞(m) := by
  rw [signed,eval_im_code]
  rfl

theorem entry_represents (Q W : PTm 1) (i x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (inst1 W x)) :
    Γ ⊢[PRAAx] represents (inst2 (entry Q W) i x)
      (signed (inst2 (positive Q W) i x) (inst2 (imaginary Q W) i x) (inst2 (negative W) i x))
      (inst1 W x*inst1 W x) := by
  simp only [entry_at,positive,imaginary,negative,weighted_at,real_at,imag_at,bias_at]
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _)
    (represents_rescale _ _ _ _ (represents_rounded _ _ _ hw))
  apply equal_of_values <;>
    simp only [re_scale,im_scale,real_value,imag_value,signed_real,signed_imag,IPRA.Q.mk_mul,map_mul] <;>
    ring

theorem orbit_represents (Q W : PTm 1) (q α a j x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (inst1 W x)) :
    let y := orbitData q α a x
    Γ ⊢[PRAAx] represents (inst2 (cycleBody (entry Q W)) j y)
      (signed (inst2 (cycleBody (positive Q W)) j y)
        (inst2 (cycleBody (imaginary Q W)) j y) (inst2 (cycleBody (negative W)) j y))
      (inst1 W x*inst1 W x) := by
  dsimp only
  ipra_rw [cycle_at,cycle_at,cycle_at,cycle_at] using [subst_signed,subst_represents]
  exact entry_represents _ _ _ _ hw

#print axioms orbit_represents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
