import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.StandardOppositeValue
import IPRADerivations.Algebra.FiniteSeries.StandardOppositeBasis
import IPRADerivations.Algebra.FiniteSeries.PackedWordEvaluation
import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerReading

/-! # Reading a pair of integer rows through the lifted basis

Pack the coefficients in increasing degree. Applying the actual matrix
to the two stacked words and taking one block then gives the packed
evaluation at the selected pair of roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12600

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers (matrixOver_action_at)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open Coefficients (coeffMul)
open CyclotomicRowsIntegerCompanion (integerRows)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_lt)
open ModularArithmetic.PackedRectangle
open OppositeOrder (order subst_order)
open ReducedResidues.UnitOrbit (cycleCount subst_cycleCount leader)
open TerminalVacuumQuadraticProductRows (constantRows basisRows)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {p D δ j k x v G H K L : PTm n}

def rowWord (q m G : PTm n) :=
  packResidueVector q m (sequence rowCoefficient m (pairT q (pairT m G)))

ipra_subst rowWord [subst_packResidueVector,subst_sequence,subst_pairT]

def oppositeBlock (f : PTm 2) (p D δ k x v G H : PTm n) :=
  let q := pw p k
  let d := order p D
  let r := cycleCount f D (p*p) x
  let m := phi D
  let col := vertical q m m one (rowWord q m G) (rowWord q m H)
  rowBlock q d r one (mul q (d*r) (two*m) one (oppositeMatrix f p D δ k x) col) v

ipra_subst oppositeBlock [subst_rowBlock,subst_mul,subst_oppositeMatrix,subst_order,subst_cycleCount,
  subst_vertical,subst_rowWord,phi,pw]

private theorem signed_point_congr (q d J b A C m : PTm n) {y z : PTm n}
    (eq : Γ ⊢[PRAAx] y ≐ z) :
    Γ ⊢[PRAAx] WordField.signedValue q d J y b A C m ≐ WordField.signedValue q d J z b A C m := by
  ipra_rw [eq] using [WordField.subst_signedValue]

private theorem packed_product (q d J : PTm n) {a b r s t : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ packResidueVector q d r)
    (hb : Γ ⊢[PRAAx] b ≐ packResidueVector q d s)
    (ht : Γ ⊢[PRAAx] t ≐ coeffMul q d J zero r s)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] packResidueVector q d t ≐ WordField.mul q d J a b := by
  ipra_rw [ha,hb,ht] using [WordField.subst_mul,subst_packResidueVector]
  exact WordPacket.pack_monic_product zero _ _ hq hd hJ

theorem opposite_block_value (δ G H : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k) (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x)) :
    let i := leader f D (p*p) x v
    Γ ⊢[PRAAx] oppositeBlock f p D δ k x v G H ≐
      packResidueVector (pw p k) (order p D) (oppositeValue p D δ k i G H) := by
  intro i
  let q := pw p k
  let d := order p D
  let m := phi D
  have hq := le_trans hp (le_base_pw hk)
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ _
  have hJ := opposite_relation_lt D k hp
  have hB : Γ ⊢[PRAAx] lt (oppositeSquareWord p D δ k) (pw q d) :=
    pack_residue_vector_lt q d _ (le_trans Common.one_le_two hq)
  refine (matrixOver_action_at (oppositeRootWord p D k) (rowWord q m G)
    (rowWord q m H) hq hd hJ hB hv).eqTrans ?_
  refine (signed_point_congr q d (oppositeRelation p D k) (oppositeSquareWord p D δ k)
    (rowWord q m G) (rowWord q m H) m (opposite_point_word D i hp hk).eqSymm).eqTrans ?_
  exact WordPacket.signed_value_eq_scalar_power rowCoefficient rowCoefficient zero
    (oppositePoint p D k i) (oppositeSquare p D δ k) m
    (pairT q (pairT m G)) (pairT q (pairT m H)) hq hd hJ

theorem opposite_block_mul_of_powers (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x))
    (powers : Γ ⊢[PRAAx] readsPowers (pw p k) (order p D) (oppositeRelation p D k) zero
      (oppositePoint p D k (leader f D (p*p) x v)) D)
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (a : Γ ⊢[PRAAx] integerRows K (phi D) zero) (b : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := oppositeBlock f p D δ k x v
    Γ ⊢[PRAAx] E (constantRows D δ G H K L) (basisRows D G H K L) ≐
      WordField.mul (pw p k) (order p D) (oppositeRelation p D k) (E G H) (E K L) := by
  intro E
  have law := opposite_value_mul_of_powers hp hk hD nd small large miss powers g h a b
  refine (opposite_block_value δ (constantRows D δ G H K L) (basisRows D G H K L)
    hp.andE₁ hk hv).eqTrans ?_
  exact packed_product (pw p k) (order p D) (oppositeRelation p D k)
    (opposite_block_value δ G H hp.andE₁ hk hv) (opposite_block_value δ K L hp.andE₁ hk hv)
    law (le_trans hp.andE₁ (le_base_pw hk)) (Common.one_le_succ _) (opposite_relation_lt D k hp.andE₁)

#print axioms opposite_block_value
#print axioms opposite_block_mul_of_powers

end LeanProofs.IPRA.Analysis.RationalMonicAction
