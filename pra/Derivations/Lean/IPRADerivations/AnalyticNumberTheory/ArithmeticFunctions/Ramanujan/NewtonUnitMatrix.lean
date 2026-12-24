import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedLength
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Combinatorics.NewtonBernoulliBound
import IPRADerivations.Foundations.GuardedTotalization

/-! # A padded multiplication matrix on the units modulo N

The unit block samples the corrected integer Newton expression at
ij mod N. Using all N indices and putting the identity on the
complement avoids computing a list of units or a table of inverses. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta subst_beta beta_room)
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.NaturalDistance (absd_le)
open LeanProofs.IPRA.IntOrder (zabs zabs_tri zabs_ofNat)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianSignedScalar (code_denominator)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalEmbeddedLength (entries column)
open RationalGaussianEmbedding (embed embed_congr subst_embed bounded_fraction_iff)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalSignedInteger (represents_one)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N a i j : PTm n}

/-- Add (−1)^e at 1 and add 1 at N−1. -/
def correction (N e a : PTm n) : ZT n :=
  ⟨eqb (par e) zero * eqb a one + eqb a (pred N), eqb (par e) one * eqb a one⟩
ipra_subst correction [par,ZT.subst]

def g (N e a : PTm n) := beta N (succ e) a + correction N e a
ipra_subst g [subst_beta,subst_correction,ZT.subst_add]

theorem correction_bound (N e a : PTm n) :
    Γ ⊢[PRAAx] le (zabs (correction N e a)) two := by
  have bit (p : PTm n) : Γ ⊢[PRAAx] le (eqb (par e) p * eqb a one) one :=
    le_congr (.eqRefl _) (one_mul _)
      (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))
  have pos : Γ ⊢[PRAAx] le (eqb (par e) zero * eqb a one + eqb a (pred N)) two :=
    le_congr (.eqRefl _) (by ipra_ring)
      (Common.add_le_add (bit zero) (Common.eqb_le_one _ _))
  exact absd_le (le_trans pos (le_add_left _ _))
    (le_trans (le_trans (bit one) Common.one_le_two) (le_add_left _ _))

theorem g_bound (e : PTm n) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] le (zabs (g N e a)) (pw two (num 4 * pw (N+e+num 3) two)) := by
  have tri := zabs_tri (ZT.toZ_add (Γ := Γ) (beta N (succ e) a) (correction N e a))
  refine le_trans (le_trans tri (add_le_add_left _ (correction_bound N e a)))
    (beta_room ha ?_ ?_ ?_)
  · ipra_le 𝔞 e + 3
  · ipra_le 𝔞 N + 1
  · ipra_le sl ha + 𝔞 a + 𝔞 e

def gate (N i j : PTm n) := eqb (gcd i N) one * eqb (gcd j N) one
ipra_subst gate [↓Gcd.subst_gcd]

def coefficient (N e i j : PTm n) :=
  sel (gate N i j) (integerCode (g N e (rem (i*j) N))) (integerCode (ZT.ofNat (eqb i j)))
ipra_subst coefficient [sel,subst_gate,subst_integerCode,subst_g,ZT.subst_ofNat]

private def body : PTm 3 := coefficient (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)
def matrix (N e : PTm n) := table body N N (pairT N e)
ipra_subst matrix [subst_table]

theorem matrix_at (e : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matrix N e) i j ≐ coefficient N e i j := by
  ipra_table hi hj [body,subst_coefficient]

theorem unit_entry (e : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ui : Γ ⊢[PRAAx] gcd i N ≐ one) (uj : Γ ⊢[PRAAx] gcd j N ≐ one) :
    Γ ⊢[PRAAx] cell (matrix N e) i j ≐ integerCode (g N e (rem (i*j) N)) :=
  (matrix_at e hi hj).eqTrans (sel_one
    ((congrMul (eqb_of_eq ui) (eqb_of_eq uj)).eqTrans (one_mul _)))

theorem padding_entry (e : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (off : Γ ⊢[PRAAx] neg (gcd i N ≐ one) ⋎ neg (gcd j N ≐ one)) :
    Γ ⊢[PRAAx] cell (matrix N e) i j ≐ integerCode (ZT.ofNat (eqb i j)) := by
  refine (matrix_at e hi hj).eqTrans (sel_zero (g := gate N i j) ?_)
  ipra_rcases off as left | right
  · exact (congrMul (eqb_of_ne left) (.eqRefl _)).eqTrans (zero_mul _)
  · exact (congrMul (.eqRefl _) (eqb_of_ne right)).eqTrans (mul_zero _)

private theorem cases_at (e : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] (cell (matrix N e) i j ≐ integerCode (g N e (rem (i*j) N))) ⋎
      (cell (matrix N e) i j ≐ integerCode (ZT.ofNat (eqb i j))) := by
  have read := matrix_at e hi hj
  have bit : Γ ⊢[PRAAx] Bit (gate N i j) :=
    band_bit (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)
  exact .orE bit (.orI₂ (read.wk.eqTrans (sel_zero Prf.hyp0)))
    (.orI₁ (read.wk.eqTrans (sel_one Prf.hyp0)))

theorem matrix_integral (N e : PTm n) :
    Γ ⊢[PRAAx] integerRect (matrix N e) N N := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_matrix,subst_cell,subst_denominatorOf]
  ipra_scope [_,_] sh _
  ipra_rcases cases_at (sh e) hi hj as h | h <;>
    exact (denominatorOf_congr h).eqTrans (code_denominator _)

private theorem code_bound {x H : PTm n} {z : ZT n} (hx : Γ ⊢[PRAAx] x ≐ integerCode z)
    (hz : Γ ⊢[PRAAx] le (zabs z) H) : Γ ⊢[PRAAx] bounded (embed x) H one :=
  bound_congr (embed_congr hx).eqSymm (.eqRefl _) (.eqRefl _)
    ((bounded_fraction_iff H (le_refl one) (le_refl one) (represents_one z)).iffMpr
      (mul_le_mul_right one hz))

theorem matrix_entries (N e : PTm n) :
    Γ ⊢[PRAAx] entries (matrix N e) N N (pw two (num 4 * pw (N+e+num 3) two)) := by
  unfold entries column
  ipra_enter [hj,hi] using [subst_matrix,subst_cell,subst_embed,subst_bounded]
  ipra_scope [_,_] sh _
  have pos : _ ⊢[PRAAx] le one (sh N) := lt_of_le_of_lt (zero_le _) hi
  ipra_rcases cases_at (sh e) hi hj as active | pad with [pos]
  · exact code_bound active (g_bound _ (div_mod_at (Common.pos_of_one_le pos)).andE₂)
  · exact code_bound pad (le_congr (zabs_ofNat _).eqSymm (.eqRefl _)
      (le_trans (Common.eqb_le_one _ _) (pw_one_le Common.one_le_two _)))

#print axioms correction_bound
#print axioms g_bound
#print axioms matrix_at
#print axioms unit_entry
#print axioms padding_entry
#print axioms matrix_integral
#print axioms matrix_entries

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
