import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstant
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.RationalConstantRemainder
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicScalarRemainderSpecialization

/-! # Recognizing constant remainders

Use entrywise equality only on sequences with a known construction.
The same recognition argument works for a reduced polynomial and for
the scalar coefficients read back from a width-one table. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.Analysis.RationalMonicConstantRows

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalHorner (evaluate)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMonicReduction (constant constant_length singleton singleton_length singleton_lookup
  reducedRemainder remainder_succ)
open GaussianRationalPolynomialBuffers (pad_length pad_leading pad_tail padBody padData)
open GaussianRationalSyntheticDivision (canonicalCoefficients qmul_congr qmul_zero_left)
open RationalGaussianEmbedding (embed embed_canonical)
open RationalIntegerNormalization (positive_form)
open RationalMonicConstantNorm (constantValues)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalGaussianEmbedding (scalarOne scalarZero embed_one)
open GaussianRationalMonicReduction (reducedQuotient quotient_length remainder_length remainder_canonical)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalSyntheticDivision (qone qone_canonical)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coincides (A B m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
ipra_subst coincides [Syn.subst_shift,Syn.shift_subst]

theorem constructed (f g : PTm 2) (A B m k x y : PTm n)
    (a : Γ ⊢[PRAAx] A ≐ sequence f m x) (b : Γ ⊢[PRAAx] B ≐ sequence g k y)
    (e : Γ ⊢[PRAAx] k ≐ m) (h : Γ ⊢[PRAAx] coincides A B m) :
    Γ ⊢[PRAAx] A ≐ B := by
  ipra_rw [e] at b
  refine a.eqTrans (Prf.eqTrans (sequences_equal_of_entries f g m x y ?_) b.eqSymm)
  ipra_enter [hi] with [a,b]
  ipra_scope i sh Δ
  have at_i := h.allOpen.wk.impE hi
  exact (entry_congr a.eqSymm (.eqRefl i)).eqTrans (at_i.eqTrans (entry_congr b (.eqRefl i)))

theorem stored (f : PTm 2) (A m x c : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (a : Γ ⊢[PRAAx] A ≐ sequence f m x) (h : Γ ⊢[PRAAx] coincides A (constant c m) m) :
    Γ ⊢[PRAAx] A ≐ constant c m :=
  constructed f padBody A (constant c m) m (pred m+length (singleton c))
    x (padData (singleton c) (pred m)) a (.eqRefl _)
    ((pad_length (singleton c) (pred m)).eqSymm.eqTrans (constant_length c m hm)) h

theorem canonical (q m : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (constant (embed q) m) :=
  RationalConstantRemainder.constant_canonical _ _ (embed_canonical _)

private theorem read_at (q m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scalarRows (RationalMonicConstant.constant q m) m) i ≐
      entry (constant (embed q) m) i := by
  have hm := positive_form (le_trans (Common.one_le_succ i) hi)
  have bound : Γ ⊢[PRAAx] le i (pred m) := by
    ipra_rw [hm] at hi
    exact Common.le_of_lt_succ hi
  refine (RationalMonicConstant.read q m i hi).eqTrans ?_
  ipra_cases (lt_or_le i (pred m)) as [before,last] with [hm,bound]
  · have skip : _ ⊢[PRAAx] lt (i+one) m := le_congr
      (congrSucc (succ_eq_add_one i)) hm.eqSymm (Order.succ_le_succ before)
    exact (qmul_congr (delta_unequal _ _ (Common.ne_of_lt skip)) (.eqRefl _)).eqTrans
      ((qmul_zero_left _).eqTrans (pad_leading (singleton (embed q)) _ _ before).eqSymm)
  · have e := le_antisymm bound last
    have hit := (congrAdd e (.eqRefl one)).eqTrans ((succ_eq_add_one _).eqSymm.eqTrans hm.eqSymm)
    have h : le (pred m) i :: Γ ⊢[PRAAx] lt zero (length (singleton (embed q))) :=
      le_congr (.eqRefl one) (singleton_length _).eqSymm (le_refl one)
    have v := (qmul_congr (delta_equal _ _ hit) (.eqRefl (embed q))).eqTrans
      (one_mul_canonical _ (embed_canonical _))
    exact v.eqTrans ((singleton_lookup _).eqSymm.eqTrans
      ((pad_tail (singleton (embed q)) (pred m) zero h).eqSymm.eqTrans
        (entry_congr (.eqRefl _) ((add_zero _).eqTrans e.eqSymm))))

theorem constant_rows (q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] scalarRows (RationalMonicConstant.constant q m) m ≐ constant (embed q) m := by
  refine stored _ _ m _ _ hm (.eqRefl _) ?_
  unfold coincides
  ipra_enter [hi] using [RationalMonicConstant.subst_constant]
  exact read_at _ _ _ hi

theorem reduction (F P q m d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] length P ≐ succ d)
    (e : Γ ⊢[PRAAx] .all (evaluate (Syn.shift P) (var 0) ≐
      evaluate (Syn.shift (constant (embed q) m)) (var 0))) :
    Γ ⊢[PRAAx] reducedRemainder (polynomial F m) P m d ≐ constant (embed q) m :=
  stored GaussianRationalPolynomialBuffers.addBody _ _ _ _ hm
    (remainder_succ _ _ _ _) (RationalConstantRemainder.coefficients F P q m d hm h e)

theorem values (G q m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantValues (matrix G m one) m (embed scalarZero) (embed q)) :
    Γ ⊢[PRAAx] scalarRows G m ≐ constant (embed q) m := by
  refine stored _ _ m _ _ hm (.eqRefl _) ?_
  unfold coincides
  ipra_enter [hi] using [RationalGaussianEmbedding.subst_embed]
  ipra_scope i sh Δ shifting [q,m]
  have v := h.allOpen.wk.impE hi
  simp only [Syn.shift,RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero,
    RationalRowSpanGaussianEmbedding.subst_matrix,one,PTm.subst_succ,PTm.subst_zero] at v
  exact v.eqTrans
    ((RationalMonicConstant.read q' m' i hi).eqSymm.eqTrans (read_at q' m' i hi))

namespace Unit

def agrees (A m : PTm n) := coincides A (constant qone m) m

theorem canonical (m : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (constant qone m) :=
  RationalConstantRemainder.constant_canonical _ _ qone_canonical

theorem values (G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantValues (matrix G m one) m (embed scalarZero) (embed scalarOne)) :
    Γ ⊢[PRAAx] scalarRows G m ≐ constant qone m := by
  have t := RationalMonicConstantRows.values G scalarOne m hm h
  exact t.eqTrans (GaussianRationalMonicReconstruction.constant_congr embed_one (.eqRefl _))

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
  exact stored GaussianRationalPolynomialBuffers.addBody _ m _ _ hm (remainder_succ C S m d) eq

#print axioms values
#print axioms unique

end Unit

#print axioms constant_rows
#print axioms reduction

end LeanProofs.IPRA.Analysis.RationalMonicConstantRows
