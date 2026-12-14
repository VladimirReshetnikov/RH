import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponential

/-! An explicit parameter with X^D = c in the packet for X^D − c.
This supplies one monic layer, independently of any comparison with a source series. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open HeckeColengthMonicTensor (monicPowerWord)
open HeckeColengthResidueAlgebra (fold_length_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetExponential (inertDegree ramifiedDegree)
open TerminalRowMultiplicity (subst_digitRows)
open BinomialReduction (relation_lt binomial_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (q D R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] monicMul q D R S (basis q D i) (basis q D one) ≐
      residueWordVector q D (remAt q D D R (pw q (succ i)) D) := by
  refine (basis_product q D R S i one hq (le_trans Common.one_le_two hD) hR hi hD).eqTrans ?_
  have add : Γ ⊢[PRAAx] i+one ≐ succ i := by ipra_ring
  have changeExp := congrAp2 powF add (.eqRefl q)
  have e := remAt_congr (.eqRefl q) (.eqRefl D) (.eqRefl D) (.eqRefl R) changeExp (.eqRefl D)
  unfold monicPowerWord
  ipra_rw [e] using [residueWordVector,subst_digitRows]

/-- Below the defining degree, successive powers are the actual basis vectors. -/
theorem generator_power (q D R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] monicPower q D R S (basis q D one) i ≐ basis q D i := by
  ipra_induct_upto i using [subst_monicPower,subst_basis]
  · exact (monic_power_zero _ _ _ _ _).eqTrans
      (unit_basis q D R S hq (le_trans Common.one_le_two hD) hR)
  · ipra_step [ih,hlt] with [hq,hD,hR,hi] using [subst_monicPower,subst_basis]
    ipra_scope j sh Δ shifting [q,D,R,S]
    have live := lt_of_le_of_lt hlt hi
    ipra_rw [monic_power_succ,ih] using [subst_monicMul]
    refine (step q' D' R' S' j hq hD hR (lt_of_lt_of_le hlt (le_of_lt hi))).eqTrans ?_
    have low := rem_of_low q' D' D' R' _ hq hR (pw_lt_exp hq live)
    ipra_rw [low] using [residueWordVector,subst_digitRows]

/-- The last multiplication reduces X^D to the constant c. -/
theorem binomial_root (q D S c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) (hc : Γ ⊢[PRAAx] lt c q) :
    let R := rootOf q c
    Γ ⊢[PRAAx] monicPower q D R S (basis q D one) D ≐
      scalarVector q D c (unit (monicPacket q D R S)) := by
  intro R
  have d := le_trans Common.one_le_two hD
  have rel := relation_lt q D c (le_trans Common.one_le_two hq) d
  have e : Γ ⊢[PRAAx] succ (pred D) ≐ D := (Common.pos_of_one_le d).eqSymm
  have live : Γ ⊢[PRAAx] lt (pred D) D := le_congr e.eqSymm (.eqRefl _) (le_refl D)
  have atD := generator_power q D R S (pred D) hq hD rel live
  have base := step q D R S (pred D) hq hD rel live
  have red := (remAt_congr (.eqRefl q) (.eqRefl D) (.eqRefl D) (.eqRefl R)
    (congrAp2 powF e (.eqRefl q)) (.eqRefl D)).eqTrans (binomial_remainder q D D c hq d d hc)
  refine (fold_length_congr (var 1) _ _ _ _ (basis q D one) e.eqSymm).eqTrans
    ((monic_power_succ _ _ _ _ _ _).eqTrans ?_)
  ipra_rw [atD,base,red,unit_basis q D R S hq d rel] using
    [subst_monicMul,residueWordVector,subst_digitRows,subst_scalarVector]
  exact constant_word q D c hq hc

/-- At exponent precision 2d the packet has both required identities, with
the searched unit supplying its own inverse. -/
theorem parameter (p d D S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le two D) :
    let q := pw p (d+d)
    let R := rootOf q p
    let U := unit (monicPacket q D R S)
    Γ ⊢[PRAAx] le one D ⋏ lt R (pw q D) ⋏
      monicPower q D R S (basis q D one) D ≐ scalarVector q D p U ⋏ monicMul q D R S U U ≐ U := by
  intro q R U
  have h : Γ ⊢[PRAAx] lt one (d+d) := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hd hd)
  have live : Γ ⊢[PRAAx] lt p q := lt_congr (pw_one p) (.eqRefl _) (pw_lt_exp hp h)
  have hq := le_trans hp (le_of_lt live)
  have pos := le_trans Common.one_le_two hD
  have rel := relation_lt q D p (le_trans Common.one_le_two hq) pos
  exact .andI pos (.andI rel (.andI (binomial_root q D S p hq hD live)
    (monic_residue_unit_square q D R S hq pos rel)))

theorem inert_degree (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (inertDegree p) :=
  le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul
    (Common.one_le_monus_of_lt one p hp) (le_trans hp (le_add_right p one)))

theorem ramified_degree (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (ramifiedDegree p) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right two (Common.one_le_monus_of_lt one p hp))

#print axioms inert_degree
#print axioms ramified_degree
#print axioms parameter
#print axioms generator_power
#print axioms binomial_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis
