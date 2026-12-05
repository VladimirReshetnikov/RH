import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAlignedBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealSieveTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftUpper

/-! Finite variation of the full corrected real numerator on arbitrary
q-aligned cutoffs. The endpoint loss tends to zero with the earlier
weight. Only the integer-root error grows with the later cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAlignedVariation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianRationalHorner (positive_product)
open PrincipalRealSieveTransfer (boundary weightedMass)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- At q-aligned cutoffs the absolute signed variation is at most
φ(q)·[(q+1)(b−a)(w_T−w_H)+bH²], in integer-root units. -/
theorem between (q K a b t h : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) (ht : Γ ⊢[PRAAx] le one t)
    (th : Γ ⊢[PRAAx] le t h) :
    let T := q*t
    let H := q*h
    let X := boundary q K a b H+weightedMass q K a b T
    let Y := boundary q K a b T+weightedMass q K a b H
    let C := phi q*monus b a*succ q
    let U := C*rootWeight K a b T
    let V := C*rootWeight K a b H
    let E := phi q*b*H*H
    Γ ⊢[PRAAx] le (X+V) (Y+U+E) ⋏ le (Y+V) (X+U+E) := by
  intro T H X Y C U V E
  have range : Γ ⊢[PRAAx] le T H := mul_le_mul_left q th
  have lower := PrincipalRealLeftPrefix.boundary_from K a b T H ha hab range
  have upper := PrincipalRealLeftUpper.boundary_from K a b T H ha hab (positive_product q t hq ht) range
  have centered := PrincipalRealAlignedBlocks.between q K a b t h hq th
  have drop := rw_anti K a b range
  refine .andI ?_ ?_
  · ipra_le 𝔞 (phi q)*sl upper+𝔞 (monus b a)*sl centered.andE₂ using
      try dsimp only [T,H,X,Y,C,U,V,E,boundary,weightedMass] at *
      try ipra_simps
      ring
  · ipra_le 𝔞 (phi q)*sl lower+𝔞 (monus b a)*sl centered.andE₁+𝔞 (phi q)*𝔞 (monus b a)*sl drop using
      try dsimp only [T,H,X,Y,C,U,V,E,boundary,weightedMass] at *
      try ipra_simps
      ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAlignedVariation
