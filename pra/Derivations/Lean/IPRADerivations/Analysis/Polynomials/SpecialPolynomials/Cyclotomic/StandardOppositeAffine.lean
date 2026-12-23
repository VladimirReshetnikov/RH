import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticAffineValue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.StandardOppositeMatrixValue

/-! # Affine combinations of blocks of the lifted evaluation matrix

One block at a time, a rational scalar with integral residue a acts
by multiplication by the constant word a mod p^k. Addition works
directly, independently of the root and orbit conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12600

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open Coefficients (coeffAdd coeffScale)
open OppositeOrder (order)
open RationalGaussianEmbedding (embed scalarOne)
open ReducedResidues.UnitOrbit (cycleCount leader)
open SpreadNeighborIntegralResidue (holds)
open TerminalVacuumCyclotomicAffineRows (affineRows)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {p D k x v G H K L A a : PTm n}

private theorem packed_affine (q d J a : PTm n) {l r y z t : PTm n}
    (hl : Γ ⊢[PRAAx] l ≐ packResidueVector q d y)
    (hr : Γ ⊢[PRAAx] r ≐ packResidueVector q d z)
    (eq : Γ ⊢[PRAAx] t ≐ coeffAdd q d y (coeffScale q d a z))
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] packResidueVector q d t ≐ WordField.plus q d l (WordField.mul q d J (rem a q) r) := by
  ipra_rw [hl,hr,eq,WordPacket.pack_sum _ _ (le_trans Common.one_le_two hq),
    WordPacket.pack_monic_scale a z hq hJ]
    using [subst_packResidueVector,WordField.subst_plus,WordField.subst_mul]

private theorem packed_add (q d : PTm n) {l r y z t : PTm n}
    (hl : Γ ⊢[PRAAx] l ≐ packResidueVector q d y)
    (hr : Γ ⊢[PRAAx] r ≐ packResidueVector q d z)
    (eq : Γ ⊢[PRAAx] t ≐ coeffAdd q d y z) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packResidueVector q d t ≐ WordField.plus q d l r := by
  ipra_rw [hl,hr,eq] using [subst_packResidueVector,WordField.subst_plus]
  exact WordPacket.pack_sum _ _ pos

theorem opposite_block_affine (δ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x))
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (u : Γ ⊢[PRAAx] integerRows K (phi D) zero) (w : Γ ⊢[PRAAx] integerRows L (phi D) zero)
    (scale : Γ ⊢[PRAAx] holds (embed A) (pw p k) a) :
    let E := oppositeBlock f p D δ k x v
    Γ ⊢[PRAAx] E (affineRows G K A (phi D)) (affineRows H L A (phi D)) ≐
      WordField.plus (pw p k) (order p D) (E G H)
        (WordField.mul (pw p k) (order p D) (oppositeRelation p D k) (rem a (pw p k)) (E K L)) := by
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have law := quadratic_value_affine (order p D) (oppositeRelation p D k) zero
    (oppositePoint p D k (leader f D (p*p) x v)) (oppositeSquare p D δ k)
    pos (Common.one_le_succ _) g h u w scale
  refine (opposite_block_value δ (affineRows G K A (phi D)) (affineRows H L A (phi D))
    hp hk hv).eqTrans ?_
  exact packed_affine (pw p k) (order p D) (oppositeRelation p D k) a
    (opposite_block_value δ G H hp hk hv) (opposite_block_value δ K L hp hk hv)
    law hq (opposite_relation_lt D k hp)

theorem opposite_block_add (δ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x))
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (u : Γ ⊢[PRAAx] integerRows K (phi D) zero) (w : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := oppositeBlock f p D δ k x v
    Γ ⊢[PRAAx] E (affineRows G K scalarOne (phi D)) (affineRows H L scalarOne (phi D)) ≐
      WordField.plus (pw p k) (order p D) (E G H) (E K L) := by
  have pos := le_trans Common.one_le_two (le_trans hp (le_base_pw hk))
  have law := quadratic_value_add (order p D) (oppositeRelation p D k) zero
    (oppositePoint p D k (leader f D (p*p) x v)) (oppositeSquare p D δ k) pos g h u w
  refine (opposite_block_value δ (affineRows G K scalarOne (phi D)) (affineRows H L scalarOne (phi D))
    hp hk hv).eqTrans ?_
  exact packed_add (pw p k) (order p D)
    (opposite_block_value δ G H hp hk hv) (opposite_block_value δ K L hp hk hv) law pos

#print axioms opposite_block_affine
#print axioms opposite_block_add

end LeanProofs.IPRA.Analysis.RationalMonicAction
