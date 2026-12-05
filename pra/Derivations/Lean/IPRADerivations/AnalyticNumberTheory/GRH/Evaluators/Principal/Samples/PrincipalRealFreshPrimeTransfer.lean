import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAlignedVariation

/-! One-step comparison after adjoining a new prime d. The full real
numerator for qd at dq·t equals d times the Euler factor (1−w_d/2^K)
times the q numerator at q·t, up to a two-sided finite error. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealFreshPrimeTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open PrincipalRealAxisHead (mass subst_mass)
open PrincipalRealSieveTransfer (boundary weightedMass)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem boundary_at (q K a b H I : PTm n) (e : Γ ⊢[PRAAx] H ≐ I) :
    Γ ⊢[PRAAx] boundary q K a b H ≐ boundary q K a b I := by
  have w : Γ ⊢[PRAAx] rootWeight K a b H ≐ rootWeight K a b I := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_rootWeight]
  exact congrMul (congrMul (.eqRefl _) e) w

private theorem mass_at (q K a b H I : PTm n) (e : Γ ⊢[PRAAx] H ≐ I) :
    Γ ⊢[PRAAx] weightedMass q K a b H ≐ weightedMass q K a b I := by
  apply congrMul (.eqRefl _)
  ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_mass]

/-- The literal finite Euler multiplication law with a two-sided
budget. The shorter cutoff is q·t in both the mass and the boundary. -/
theorem compare (q K a b d t : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime d) (fresh : Γ ⊢[PRAAx] gcd d q ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) :
    let L := q*t
    let H := d*L
    let Q := q*d
    let D := unit K
    let g := monus D (rootWeight K a b d)
    let X := D*boundary Q K a b H+d*g*weightedMass q K a b L
    let Y := D*weightedMass Q K a b H+d*g*boundary q K a b L
    let cost := phi q*monus b a*succ q*rootWeight K a b L+phi q*b*H*H+num 4*q*b*L
    Γ ⊢[PRAAx] le X (Y+d*D*cost) ⋏ le Y (X+d*D*cost) := by
  intro L H Q D g X Y cost
  let I := q*(d*t)
  have hL := positive_product q t hq ht
  have hd := le_trans Common.one_le_two hp.andE₁
  have ht' : Γ ⊢[PRAAx] le t (d*t) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right t hd)
  have strip := PrincipalRealSieveTransfer.signed q K a b d L (le_trans ha hab) hq hp fresh hL
  have var := PrincipalRealAlignedVariation.between q K a b t (d*t) hq ha hab ht ht'
  have eq : Γ ⊢[PRAAx] I ≐ H := by dsimp only [I,H,L]; ipra_ring
  have eB := natEq (boundary_at q K a b I H eq)
  have eM := natEq (mass_at q K a b I H eq)
  have hx : Γ ⊢[PRAAx] le (rootWeight K a b d) D := rw_le K a b d
  have gap := natEq (eq_add_of_le hx)
  have extra := zero_le (Γ := Γ) (d*D*(phi q*monus b a*succ q*rootWeight K a b I))
  refine .andI ?_ ?_
  · ipra_le sl strip.andE₁+𝔞 d*𝔞 D*sl var.andE₁+sl extra using
      try dsimp only [X,Y,cost,g,Q,D,L,H,I] at *
      try ipra_simps
      rw [eB,eM,gap]
      ring
  · ipra_le sl strip.andE₂+𝔞 d*𝔞 D*sl var.andE₂+sl extra using
      try dsimp only [X,Y,cost,g,Q,D,L,H,I] at *
      try ipra_simps
      rw [eB,eM,gap]
      ring

/-- Arithmetic payment of one positive finite factor. This covers both a
fresh prime, with its sampled Euler factor g/D, and a repeated prime,
for which g=D. -/
theorem pay (q d b D g Xpos Xmass Ypos Ymass cost : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] le two d)
    (margin : Γ ⊢[PRAAx] le D (num 4*g))
    (link : Γ ⊢[PRAAx] le (D*Ymass+d*g*Xpos) (D*Ypos+d*g*Xmass+d*D*cost)) :
    Γ ⊢[PRAAx] le (num 32*q*q*cost) (b*D) ⟶
      le (b*D+num 4*q*q*Xmass) (num 4*q*q*Xpos) ⟶
      le (b*D+num 4*(q*d)*(q*d)*Ymass) (num 4*(q*d)*(q*d)*Ypos) := by
  let budget := le (num 32*q*q*cost) (b*D)
  let base := le (b*D+num 4*q*q*Xmass) (num 4*q*q*Xpos)
  let Δ := base :: budget :: Γ
  refine .impI (.impI ?_)
  have paid : Δ ⊢[PRAAx] budget := Prf.hyp1
  have cur : Δ ⊢[PRAAx] base := Prf.hyp0
  have early : Δ ⊢[PRAAx] le (d*b*D+num 32*q*q*Ymass) (num 32*q*q*Ypos) := by
    apply mul_le_cancel_at (Common.pos_of_one_le hD.wk.wk)
    ipra_le 32*Groth.ι (IPRA.Q.mk Δ q)*Groth.ι (IPRA.Q.mk Δ q)*sl link.wk.wk+
      8*Groth.ι (IPRA.Q.mk Δ d)*Groth.ι (IPRA.Q.mk Δ g)*sl cur+
      Groth.ι (IPRA.Q.mk Δ d)*Groth.ι (IPRA.Q.mk Δ D)*sl paid+
      2*Groth.ι (IPRA.Q.mk Δ d)*Groth.ι (IPRA.Q.mk Δ b)*Groth.ι (IPRA.Q.mk Δ D)*sl margin.wk.wk using
      try dsimp only [base,budget] at *
      try ipra_simps
      ring
  have d3 : Δ ⊢[PRAAx] le (num 8) (d*d*d) := le_congr (by ipra_ring) (.eqRefl _)
    (Common.mul_le_mul (Common.mul_le_mul hd.wk.wk hd.wk.wk) hd.wk.wk)
  apply mul_le_cancel_at (d := num 8) (Common.succ_pos _)
  ipra_le Groth.ι (IPRA.Q.mk Δ d)*Groth.ι (IPRA.Q.mk Δ d)*sl early+
    Groth.ι (IPRA.Q.mk Δ b)*Groth.ι (IPRA.Q.mk Δ D)*sl d3 using
    try ipra_simps
    ring

/-- A paid local rounding budget carries the lower margin 1/(4q³)
to 1/(4(qd)³). Here each signed numerator already includes the
factor q from clearing the normalized Euler density. -/
theorem floor_step (q K a b d t : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime d)
    (fresh : Γ ⊢[PRAAx] gcd d q ≐ one) (ht : Γ ⊢[PRAAx] le one t) :
    let L := q*t
    let H := d*L
    let Q := q*d
    let D := unit K
    let cost := phi q*monus b a*succ q*rootWeight K a b L+phi q*b*H*H+num 4*q*b*L
    Γ ⊢[PRAAx] le (num 32*q*q*cost) (b*D) ⟶
      le (b*D+num 4*q*q*weightedMass q K a b L) (num 4*q*q*boundary q K a b L) ⟶
      le (b*D+num 4*Q*Q*weightedMass Q K a b H) (num 4*Q*Q*boundary Q K a b H) := by
  intro L H Q D cost
  let x := rootWeight K a b d
  let g := monus D x
  have hD := unit_positive (Γ := Γ) K
  have gap := PrincipalRealRootProduct.three_quarters K a b d (le_trans ha hab) half hp.andE₁
  have hx : Γ ⊢[PRAAx] le x D := rw_le K a b d
  have eg := natEq (eq_add_of_le hx)
  have margin : Γ ⊢[PRAAx] le D (num 4*g) := by
    ipra_le sl gap using
      try dsimp only [g,x,D] at *
      try ipra_simps
      linear_combination -4*eg
  have link := (compare q K a b d t ha hab hq hp fresh ht).andE₂
  exact pay _ _ _ _ _ _ _ _ _ _ hD hp.andE₁ margin link

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealFreshPrimeTransfer
