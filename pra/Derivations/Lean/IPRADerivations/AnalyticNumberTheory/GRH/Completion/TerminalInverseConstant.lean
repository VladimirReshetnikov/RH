import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseCheck
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicRemainderUniqueness

/-! Recover the actual padded constant buffer from the inverse
column. For two monic decompositions, coefficient uniqueness is
enough because both returned buffers are constructed sequences. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseConstant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianMonicCyclicBasis (basis)
open GaussianPolynomialMonicCompanion (pad_canonical)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMonicReduction (constant constant_length singleton singleton_length singleton_lookup
  reducedRemainder reducedQuotient quotient_length remainder_length remainder_succ remainder_canonical)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (pad_length pad_leading pad_tail padBody padData addBody)
open GaussianRationalSyntheticDivision (qone qone_canonical canonicalCoefficients)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (embed embed_one scalarOne scalarZero)
open RationalIntegerNormalization (positive_form)
open RationalMonicConstantNorm (constantValues)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem canonical (m : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (constant qone m) := by
  apply pad_canonical
  unfold canonicalCoefficients
  ipra_enter [hi]
  ipra_scope i sh Δ
  ipra_rw [singleton_length qone] at hi
  ipra_rw [le_antisymm (Common.le_of_lt_succ hi) (zero_le i)]
  exact canonical_congr (singleton_lookup qone) qone_canonical

private theorem at_index (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (constant qone m) i ≐ basis m zero i := by
  have hm := positive_form (le_trans (Common.one_le_succ i) hi)
  have bound : Γ ⊢[PRAAx] le i (pred m) := by
    ipra_rw [hm] at hi
    exact Common.le_of_lt_succ hi
  ipra_cases (lt_or_le i (pred m)) as [before,last] with [hm,bound]
  · have skip : _ ⊢[PRAAx] lt (i+one) m := le_congr
      (congrSucc (succ_eq_add_one i)) hm.eqSymm (Order.succ_le_succ before)
    exact (pad_leading (singleton qone) _ _ before).eqTrans
      (delta_unequal _ _ (Common.ne_of_lt skip)).eqSymm
  · have e := le_antisymm bound last
    have hit := (congrAdd e (.eqRefl one)).eqTrans ((succ_eq_add_one _).eqSymm.eqTrans hm.eqSymm)
    have h : le (pred m) i :: Γ ⊢[PRAAx] lt zero (length (singleton qone)) :=
      le_congr (.eqRefl one) (singleton_length qone).eqSymm (le_refl one)
    exact (entry_congr (.eqRefl _) (e.eqTrans (add_zero _).eqSymm)).eqTrans
      ((pad_tail (singleton qone) (pred m) zero h).eqTrans
        ((singleton_lookup qone).eqTrans (delta_equal _ _ hit).eqSymm))

def coincides (A B m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
ipra_subst coincides [Syn.subst_shift,Syn.shift_subst]

def agrees (A m : PTm n) := coincides A (constant qone m) m

private theorem constructed (f g : PTm 2) (A B m k x y : PTm n)
    (a : Γ ⊢[PRAAx] A ≐ sequence f m x) (b : Γ ⊢[PRAAx] B ≐ sequence g k y)
    (e : Γ ⊢[PRAAx] k ≐ m) (h : Γ ⊢[PRAAx] coincides A B m) :
    Γ ⊢[PRAAx] A ≐ B := by
  ipra_rw [e] at b
  refine a.eqTrans (Prf.eqTrans (sequences_equal_of_entries f g m x y ?_) b.eqSymm)
  ipra_enter [hi] with [a,b,h]
  ipra_scope i sh Δ
  ipra_specialize h at i as at_i with [hi] using [coincides]
  exact (entry_congr a.eqSymm (.eqRefl i)).eqTrans (at_i.eqTrans (entry_congr b (.eqRefl i)))

private theorem stored (f : PTm 2) (A m x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (a : Γ ⊢[PRAAx] A ≐ sequence f m x) (h : Γ ⊢[PRAAx] agrees A m) :
    Γ ⊢[PRAAx] A ≐ constant qone m :=
  constructed f padBody A (constant qone m) m (pred m+length (singleton qone))
    x (padData (singleton qone) (pred m)) a (.eqRefl _)
    ((pad_length (singleton qone) (pred m)).eqSymm.eqTrans (constant_length qone m hm)) h

theorem values (G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantValues (matrix G m one) m (embed scalarZero) (embed scalarOne)) :
    Γ ⊢[PRAAx] scalarRows G m ≐ constant qone m := by
  refine stored _ (scalarRows G m) m _ hm (.eqRefl _) ?_
  unfold agrees coincides
  ipra_enter [hi] with [h] using [RationalMonicConstantNorm.subst_constantValues]
  ipra_scope i sh Δ shifting [m]
  ipra_specialize h at i as row with [hi] using [constantValues]
  ipra_rw [embed_one] at row
  exact row.eqTrans ((qmul_one_right _ (delta_canonical _ _)).eqTrans (at_index m' i hi).eqSymm)

theorem unique (C S m d P e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (head : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hP : Γ ⊢[PRAAx] length P ≐ succ e)
    (h : Γ ⊢[PRAAx] sameDecomposition C (reducedQuotient C S m d) P
      (reducedRemainder C S m d) (constant qone m)) :
    Γ ⊢[PRAAx] reducedRemainder C S m d ≐ constant qone m := by
  have eq : Γ ⊢[PRAAx] agrees (reducedRemainder C S m d) m :=
    remainder_coefficients_unique_lengths C _ P _ _ m (succ d) e hC head
      (quotient_length _ _ _ _) hP (remainder_length _ _ _ _) (constant_length qone m hm)
      (remainder_canonical _ _ _ _) (canonical m) h
  exact stored GaussianRationalPolynomialBuffers.addBody _ m _ hm (remainder_succ C S m d) eq

#print axioms values
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseConstant
