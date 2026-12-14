import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar

/-! The ramified parameter in the packet for X^(2(p−1)) + p.
Here the leading unit is fixed at −1. No identification with the
coefficients of a curve is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open HeckeColengthResidueAlgebra (fold_length_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open TerminalJetExponential (inertDegree ramifiedDegree)
open BinomialReduction (relation_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Scaling a negative vector by c gives scalar q−c on the original vector. -/
theorem scale_negative (q D c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le c q) :
    Γ ⊢[PRAAx] scalarVector q D c (scalarVector q D (monus q one) A) ≐
      scalarVector q D (monus q c) A := by
  have e : Γ ⊢[PRAAx] c*monus q one+q*one ≐ monus q c+q*c := by
    ipra_lc natEq (eq_add_of_le hc) - 𝔞 c * natEq (eq_add_of_le hq)
  have pos := Common.pos_of_one_le hq
  refine (scalar_vector_multiply _ _ _ _ _ hq).eqTrans (Theta.scalar_residue_congr _ _ _ _ _ hq ?_)
  exact (rem_add_mul' pos).eqSymm.eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul' pos))

/-- The actual vector representing −1 is its own inverse. -/
theorem negative_unit_square (q D R S : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    let U := unit (monicPacket q D R S)
    let V := scalarVector q D (monus q one) U
    Γ ⊢[PRAAx] monicMul q D R S V V ≐ U := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  have e : Γ ⊢[PRAAx] monicMul q D R S (unit (monicPacket q D R S))
      (unit (monicPacket q D R S)) ≐ unit (monicPacket q D R S) :=
    monic_residue_unit_square q D R S hq hD hR
  ipra_rw [monic_scalar_left _ _ _ _ _ _ _ pos,monic_scalar_right _ _ _ _ _ _ _ pos hD,e,
    scale_negative q D _ _ pos (Common.monus_le_self q one),Common.monus_monus_of_le pos,
    unit_basis q D R S hq hD hR] using [subst_scalarVector,subst_monicMul]
  refine (constant_word q D one hq hq).eqSymm.eqTrans ?_
  unfold basis
  ipra_rw [pw_zero] using [residueWordVector,subst_digitRows]

private theorem negative_root (q D S p : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hpq : Γ ⊢[PRAAx] lt p q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := rootOf q (monus q p)
    Γ ⊢[PRAAx] monicPower q D R S (basis q D one) D ≐
      scalarVector q D (monus q p) (unit (monicPacket q D R S)) := by
  have hn : Γ ⊢[PRAAx] lt (monus q p) q :=
    le_congr (by ipra_ring) (eq_add_of_le (le_of_lt hpq)).eqSymm
      (add_le_add_right (monus q p) (le_trans Common.one_le_two hp))
  exact binomial_root q D S _ (le_trans hp (le_of_lt hpq)) hD hn

private theorem room (p d : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt p (pw p (d+d)) := by
  have h : Γ ⊢[PRAAx] lt one (d+d) := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hd hd)
  exact lt_congr (pw_one p) (.eqRefl _) (pw_lt_exp hp h)

/-- At double precision the negative parameter satisfies the packet guards
with both U and V equal to the scalar −1. -/
theorem ramified_parameter (p d S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p (d+d)
    let D := ramifiedDegree p
    let R := rootOf q (monus q p)
    let U := scalarVector q D (monus q one) (unit (monicPacket q D R S))
    Γ ⊢[PRAAx] le one D ⋏ lt R (pw q D) ⋏
      monicPower q D R S (basis q D one) D ≐ scalarVector q D p U ⋏
      monicMul q D R S U U ≐ unit (monicPacket q D R S) := by
  intro q D R U
  have live := room p d hp hd
  have hq := le_trans hp (le_of_lt live)
  have pos := le_trans Common.one_le_two hq
  have dims := ramified_degree p hp
  have dim := le_trans Common.one_le_two dims
  have rel := relation_lt q D (monus q p) pos dim
  exact .andI dim (.andI rel (.andI ((negative_root q D S p hp live dims).eqTrans
    (scale_negative q D p _ pos (le_of_lt live)).eqSymm) (negative_unit_square q D R S hq dim rel)))

/-- For I = p−1 the element π = X^I squares to the scalar −p. -/
theorem ramified_square (p d S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p (d+d)
    let D := ramifiedDegree p
    let R := rootOf q (monus q p)
    let π := monicPower q D R S (basis q D one) (monus p one)
    Γ ⊢[PRAAx] monicMul q D R S π π ≐ scalarVector q D (monus q p) (unit (monicPacket q D R S)) := by
  intro q D R π
  have live := room p d hp hd
  have hq := le_trans hp (le_of_lt live)
  have dims := ramified_degree p hp
  have dim := le_trans Common.one_le_two dims
  have rel := relation_lt q D (monus q p) (le_trans Common.one_le_two hq) dim
  have e : Γ ⊢[PRAAx] monus p one + monus p one ≐ D := by
    unfold D ramifiedDegree
    ipra_ring
  refine (monic_power_add q D R S (basis q D one) _ _ hq dim rel).eqSymm.eqTrans ?_
  exact (fold_length_congr (var 1) _ _ _ _ (basis q D one) e).eqTrans
    (negative_root q D S p hp live dims)

/-- For the inert scale I = D the corresponding element is p itself. -/
theorem inert_parameter (p d S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p (d+d)
    let D := inertDegree p
    let R := rootOf q p
    Γ ⊢[PRAAx] monicPower q D R S (basis q D one) D ≐
      scalarVector q D p (unit (monicPacket q D R S)) :=
  (parameter p d _ S hp hd (inert_degree p hp)).andE₂.andE₂.andE₁

#print axioms scale_negative
#print axioms negative_unit_square
#print axioms ramified_parameter
#print axioms ramified_square
#print axioms inert_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis
