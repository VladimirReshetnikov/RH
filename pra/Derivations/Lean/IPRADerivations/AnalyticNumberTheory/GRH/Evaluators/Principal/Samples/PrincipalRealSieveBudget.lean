import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealSievedMass

/-! A signed real-axis estimate after removing one prime's multiples.
All finite prefix and boundary errors are kept on the literal common
dyadic denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSieveBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open PrincipalRealAxisHead (mass)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- On the critical real interval the boundary with density (d−1)/d
dominates the coprime mass with a signed margin 1/16 at every aligned
cutoff, provided 128 H²≤2ᴷ. At primes this density is exactly φ(d)/d. -/
theorem numerator (K a b d L : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le two d) (hL : Γ ⊢[PRAAx] le one L)
    (clock : Γ ⊢[PRAAx] le (num 128*((d*L)*(d*L))) (unit K)) :
    let H := d*L
    let D := unit K
    Γ ⊢[PRAAx] le (num 16*(monus b a*mass d K a b H)+b*D)
      (num 16*(b*monus d one*L*rootWeight K a b H)) := by
  intro H D
  let x := rootWeight K a b d
  let v := rootWeight K a b L
  let w := rootWeight K a b H
  let c := monus b a
  let g := monus D x
  have hb := le_trans ha hab
  have hd1 := le_trans Common.one_le_two hd
  have hD := unit_positive (Γ := Γ) K
  have hLH : Γ ⊢[PRAAx] le L H := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right L hd1)
  have hHH : Γ ⊢[PRAAx] le L (H*H) := le_trans hLH (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right H (le_trans hL hLH)))
  have hsq := Common.mul_le_mul hLH hLH
  have hX : Γ ⊢[PRAAx] le x D := rw_le K a b d
  have hV : Γ ⊢[PRAAx] le v D := rw_le K a b L
  have hG : Γ ⊢[PRAAx] le g D := Common.monus_le_self _ _
  have hC : Γ ⊢[PRAAx] le c b := Common.monus_le_self _ _
  have eg := natEq (eq_add_of_le hX)
  have ed := natEq (eq_add_of_le hd1)
  have lq := PrincipalRealRootProduct.three_quarters K a b d hb half hd
  have gap : Γ ⊢[PRAAx] le D (num 4*g) := by
    ipra_le sl lq using
      try dsimp only [g,x,D] at *
      try ipra_simps
      linear_combination -4*eg
  have floor : Γ ⊢[PRAAx] le (D*b) ((num 4*g)*(two*a)) := Common.mul_le_mul gap half
  have root := (PrincipalRealRootProduct.product K a b d L hb hd1 hL).andE₂
  have edge : Γ ⊢[PRAAx] le (D*w) (x*v+num 3*D) := by
    ipra_le sl root+sl hX+sl hV+sl hD using
      try dsimp only [H,D,x,v,w] at *
      try ipra_simps
      ring
  have sieve := PrincipalRealSievedMass.aligned K a b d L hb hd
  have trans := PrincipalRealLeftPrefix.boundary_from K a b L H ha hab hLH
  have initial := PrincipalRealLeftPrefix.boundary_mass K a b L ha hab hL
  have err1 := Common.mul_le_mul hG hsq
  have err2 := Common.mul_le_mul hC hHH
  change Γ ⊢[PRAAx] le (num 128*(H*H)) D at clock
  have paid : Γ ⊢[PRAAx] le (num 96*(H*H)) D := le_trans (le_of_eq_add (d := num 32*(H*H)) (by ipra_ring)) clock
  apply mul_le_cancel_at (Common.pos_of_one_le hD)
  ipra_le 16*𝔞 c*sl sieve + 16*𝔞 D*sl trans + 16*𝔞 g*sl initial + 16*𝔞 b*𝔞 L*sl edge +
      2*𝔞 D*sl floor + 16*𝔞 b*sl err1 + 16*𝔞 D*sl err2 + 48*𝔞 b*𝔞 D*sl hHH + 𝔞 b*𝔞 D*sl paid using
    try dsimp only [H,D,x,v,w,c,g] at *
    try ipra_simps
    linear_combination 16*𝔞 b*𝔞 L*𝔞 (rootWeight K a b L)*eg -
      16*𝔞 (monus b a)*𝔞 (mass one K a b L)*eg -
      16*𝔞 b*𝔞 L*𝔞 (rootWeight K a b (d*L))*𝔞 (unit K)*ed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSieveBudget
