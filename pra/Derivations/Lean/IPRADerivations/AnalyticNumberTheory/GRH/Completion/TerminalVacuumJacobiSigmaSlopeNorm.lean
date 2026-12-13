import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopePair

/-! Control both directions of the radial perturbation by one
constant depending only on the discriminant and lattice vector. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_tri zabs_scale zabs_neg)
open TerminalVacuumJacobiHermitianBasis (normNumerator realPair lattice_norm_difference realCoordinate)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaSlopePair (mass real_bound)
open TerminalVacuumJacobiSigmaWeightDecay (small_square)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def slope (d : PTm n) (u v : ZT n) := one+d+two*mass d u v

private theorem perturb (A B C U N : PTm n) (w : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A-ZT.ofNat B)
      (ZT.ofNat (two*N)*w+ZT.ofNat C)) :
    let E := U*(B+two*N*zabs w)
    Γ ⊢[PRAAx] le (U*A) (U*C+E) ⋏ le (U*C) (U*A+E) := by
  let y := ZT.ofNat B
  let z := ZT.ofNat (two*N)*w
  have k : Γ ⊢[PRAAx] le (zabs (y+z)) (B+two*N*zabs w) :=
    le_congr (.eqRefl _) (congrAdd (zabs_ofNat _) (zabs_scale _ _)) (zabs_tri (ZT.toZ_add _ _))
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A) (ZT.ofNat C+(y+z)) := by
    ipra_lc [y,z] ZT.toZ_eq h
  have r : Γ ⊢[PRAAx] le (zabs (ZT.ofNat A)) (zabs (ZT.ofNat C)+zabs (y+z)) :=
    zabs_tri ((ZT.toZ_eq e).trans (ZT.toZ_add _ _))
  have s : Γ ⊢[PRAAx] le (zabs (ZT.ofNat C)) (zabs (ZT.ofNat A)+zabs (-(y+z))) := by
    apply zabs_tri
    simp only [ZT.toZ_neg]
    have t := (ZT.toZ_eq e).trans (ZT.toZ_add _ _)
    linear_combination -t
  ipra_rw [zabs_ofNat A,zabs_ofNat C] at r
  ipra_rw [zabs_ofNat C,zabs_ofNat A,zabs_neg (y+z)] at s
  dsimp only
  exact .andI (by ipra_le 𝔞 U*(sl r+sl k)) (by ipra_le 𝔞 U*(sl s+sl k))

theorem norm_bounds (U N d : PTm n) (a b u v : ZT n)
    (hU : Γ ⊢[PRAAx] le one U) (small : Γ ⊢[PRAAx] le (U*size a b) N) :
    let A := normNumerator d (displace N a u) (displace N b v)
    let C := N*N*normNumerator d u v
    let E := slope d u v*(N*N)
    Γ ⊢[PRAAx] le (U*A) (U*C+E) ⋏ le (U*C) (U*A+E) := by
  intro A C E
  have h := perturb A (normNumerator d a b) C U N (realPair d a b u v)
    (by ipra_lc [A,C] ZT.toZ_eq (lattice_norm_difference (Γ := Γ) d N a b u v))
  have pair : Γ ⊢[PRAAx] le (U*zabs (realPair d a b u v)) (mass d u v*N) :=
    le_trans (mul_le_mul_left U (real_bound d a b u v))
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (mass d u v) small))
  have x := small_square U (zabs (realCoordinate a b)) N
    (le_trans (mul_le_mul_left _ (le_add_right _ _)) small) hU
  have y := small_square U (zabs b) N (le_trans (mul_le_mul_left _ (le_add_left _ _)) small) hU
  have pay : Γ ⊢[PRAAx] le (U*(normNumerator d a b+two*N*zabs (realPair d a b u v))) E := by
    unfold E slope normNumerator
    ipra_le sl x+𝔞 d*sl y+2*𝔞 N*sl pair
  exact .andI (le_trans h.andE₁ (add_le_add_left _ pay)) (le_trans h.andE₂ (add_le_add_left _ pay))

#print axioms norm_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeNorm
