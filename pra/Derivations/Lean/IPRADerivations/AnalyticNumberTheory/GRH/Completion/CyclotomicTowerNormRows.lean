import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormQuotient

/-! Construct the integer row list obtained by dividing each singleton coefficient by a common positive divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at)
open CyclotomicRowsIntegerScalars (integerEntries integer_entry_at denominator_congr)
open CyclotomicTowerNormEntries (coeff subst_coeff scaledRows)
open CyclotomicTowerNormQuotient (quotient subst_quotient quotient_integer quotient_exact)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup subst_singleton)
open RationalArgmin (rationalEq_congr)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisible (G f R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift f) ⟶
    dvd (Syn.shift R) (zabs (numeratorOf (coeff (Syn.shift G) (var 0)))))
ipra_subst divisible [Syn.subst_shift,Syn.shift_subst]

theorem divisible_at (G f R i : PTm n)
    (h : Γ ⊢[PRAAx] divisible G f R) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] dvd R (zabs (numeratorOf (coeff G i))) := by
  ipra_elim h at i with [hi] using [divisible]

theorem coeff_integer (G f i : PTm n)
    (h : Γ ⊢[PRAAx] integerRows G f zero) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] denominatorOf (coeff G i) ≐ one :=
  integer_entry_at _ _ _ (integer_row_at G f zero i h hi) (zero_lt_succ zero)

def rowBody : PTm 2 :=
  singleton (quotient (coeff (fstT (var 1)) (var 0)) (sndT (var 1)))

def dividedRows (G f R : PTm n) := sequence rowBody f (pairT G R)
ipra_subst dividedRows

theorem divided_length (G f R : PTm n) :
    Γ ⊢[PRAAx] length (dividedRows G f R) ≐ f :=
  sequence_length _ _ _

theorem divided_lookup (G f R i : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (dividedRows G f R) i ≐ singleton (quotient (coeff G i) R) := by
  refine (sequence_decode rowBody hi).eqTrans ?_
  simp only [rowBody, inst2, subst_singleton, subst_quotient, subst_coeff,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw [fst_pair, snd_pair]

theorem divided_shape (G f R : PTm n) :
    Γ ⊢[PRAAx] rowShape (dividedRows G f R) f zero := by
  unfold rowShape
  ipra_enter [hi]
  exact (congrFst (divided_lookup _ _ _ _ hi)).eqTrans (singleton_length _)

theorem divided_entry (G f R i s : PTm n) (hi : Γ ⊢[PRAAx] lt i f)
    (hs : Γ ⊢[PRAAx] s ≐ zero) :
    Γ ⊢[PRAAx] entry (entry (dividedRows G f R) i) s ≐ quotient (coeff G i) R :=
  (entry_congr (divided_lookup G f R i hi) hs).eqTrans (singleton_lookup _)

theorem divided_integer (G f R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] divisible G f R) :
    Γ ⊢[PRAAx] integerRows (dividedRows G f R) f zero := by
  unfold integerRows integerEntries
  ipra_enter [hi,hs] with [hR,h]
  have s0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hs) (zero_le _)
  exact (denominator_congr (divided_entry _ _ _ _ _ hi s0)).eqTrans
    (quotient_integer _ _ hR (divisible_at _ _ _ _ h hi))

private theorem multiply_congr {x y : PTm n} (t : PTm n)
    (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] RationalArithmetic.multiply t x ≐ RationalArithmetic.multiply t y :=
  (RationalArithmetic.multiply_at _ _).eqSymm.eqTrans
    ((congrAp2 RationalArithmetic.multiplyF (.eqRefl _) e).eqTrans (RationalArithmetic.multiply_at _ _))

theorem divided_exact (G f R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (iG : Γ ⊢[PRAAx] integerRows G f zero) :
    Γ ⊢[PRAAx] scaledRows G (dividedRows G f R) f R := by
  unfold scaledRows
  ipra_enter [hi] with [hR,iG]
  have e := divided_entry (Syn.shift G) _ (Syn.shift R) _ _ hi (.eqRefl zero)
  exact rationalEq_congr (.eqRefl _) (multiply_congr _ e.eqSymm)
    (quotient_exact _ _ hR (coeff_integer _ _ _ iG hi))

#print axioms divisible_at
#print axioms coeff_integer
#print axioms divided_length
#print axioms divided_lookup
#print axioms divided_shape
#print axioms divided_entry
#print axioms divided_integer
#print axioms divided_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormRows
