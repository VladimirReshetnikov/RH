import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedHomogeneous
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSingle

/-! A single prime-independent annihilator. The actual terms used in
the unscaled relation depend only on the field table, the determinant
element and its power. All finite places price the same coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedUniform

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open PhiLower (prime_two)
open Primes (prime)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalMatrixProductDeterminant (product_cell_embedding)
open TerminalCrossScalar (rows shaped)
open TerminalIndexedCharge (weight charged source at_power)
open TerminalIndexedHomogeneous (adjusted column dot prices integral)
open TerminalIndexedOrbit (at_row basis vector)
open TerminalIndexedRelation (point relation at_last)
open TerminalIndexedSolver (solution solve)
open TerminalLocalCoefficient (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transport_at (p F G m S a b C i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] relation two F G m S zero zero zero C) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] point p F G m S a b zero (adjusted p a b C m) i := by
  let Y := basis p F G m S a b zero
  let D := rows (adjusted p a b C m) m
  have hm := le_trans (Common.one_le_succ i) hi
  have e := (at_last two F G m S zero zero zero C i h hi).eqTrans
    (right_map_cell (source F G m S) (column C m) m m m i zero hi hm)
  have left := (at_row F (vector p F G m S a b zero m) m i hi).eqSymm.eqTrans
    ((at_power p F G m S a b i m hp len hf hi).eqTrans (qmul_congr (.eqRefl _) e))
  have right := (product_cell_embedding Y D m i zero hi hm).eqTrans
    ((product_lookup _ _ _ _ _ hi hm).eqTrans (dot p F G m S a b C i hp len hf hi))
  exact (embed_eq_iff _ _).iffMp (left.eqTrans right.eqSymm)

theorem transport (p F G m S a b C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] relation two F G m S zero zero zero C) :
    Γ ⊢[PRAAx] relation p F G m S a b zero (adjusted p a b C m) := by
  unfold relation
  ipra_enter [hi] with [hp,len,hf,h] using [Fermat.subst_prime,subst_length,subst_rowShape]
  exact transport_at _ _ _ _ _ _ _ _ _ hp len hf h hi

def polynomial (F m X S : PTm n) := solution two (rows F m) X m S zero zero
ipra_subst polynomial [TerminalCrossScalar.subst_rows]

theorem unscaled (F m X S : PTm n) :
    Γ ⊢[PRAAx] relation two (rows F m) X m S zero zero zero (polynomial F m X S) :=
  solve _ _ _ _ _ _ _ prime_two (sequence_length _ _ _) (shaped _ _)

theorem single (p F m X S C : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (h : Γ ⊢[PRAAx] relation two (rows F m) X m S zero zero zero C)
    (ok : Γ ⊢[PRAAx] prices p e.pos e.neg C m) :
    Γ ⊢[PRAAx] TerminalIndexedSingle.test p F m X S (adjusted p e.pos e.neg C m) e :=
  .andI hf (.andI (integral _ _ _ _ _ hp ok)
    (transport _ _ _ _ _ _ _ _ hp (sequence_length _ _ _) (shaped _ _) h))

theorem computed (p F m X S : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (ok : Γ ⊢[PRAAx] prices p e.pos e.neg (polynomial F m X S) m) :
    Γ ⊢[PRAAx] TerminalIndexedSingle.test p F m X S
      (adjusted p e.pos e.neg (polynomial F m X S) m) e :=
  single _ _ _ _ _ _ _ hp hf (unscaled F m X S) ok

#print axioms transport
#print axioms computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedUniform
