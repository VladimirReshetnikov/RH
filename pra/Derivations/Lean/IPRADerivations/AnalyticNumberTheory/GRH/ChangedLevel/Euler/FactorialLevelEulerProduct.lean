import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalNameAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianZeroTail
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes

/-! A common factorial level removes every term from 2 through M.
At a strict right-half-plane rational point this gives a cofinal
finite Euler product for the actual retained character name. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FactorialLevelEulerProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' eq_one_of_coprime_dvd)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qzero qmul qmul_canonical positive_product)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qone_canonical)
open GaussianRationalFiniteSum (sum sum_singleton)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianNameArithmetic (multiply_at multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at)
open GeneratedExponentTables (count subst_count)
open RawCharacterPrunedSampling (shortPrefix)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open ChangedLevelPrimePrefix (source_row source_sample_zero prefixData subst_prefixData)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelNamedEulerQuotient (sourceData correctionData productData productF correctionF)
open ChangedLevelNamedEulerStep (rawF)
open CorrectedCharacterWeightedTail (body)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def modulus (q M : PTm n) := q*fact M

ipra_subst modulus [Products.fact,subst_ap2,PTm.subst_zero]

theorem modulus_positive (q M : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (modulus q M) :=
  positive_product q (fact M) hq (Common.one_le_of_pos (Primes.fact_pos M))

private theorem nonunit (q M i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (h1 : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] neg (gcd (succ i) (modulus q M) ≐ one) := by
  have hn := Common.succ_pos (Γ := Γ) i
  have divides := eq_of_dvd' hn (Primes.dvd_fact hi)
  have atLevel : Γ ⊢[PRAAx] dvd (succ i) (modulus q M) :=
    dvd_of_eq' hn (w := q*quo (fact M) (succ i))
      ((congrMul (.eqRefl q) divides).eqTrans (by ipra_ring))
  apply Prf.impI
  have equal := eq_one_of_coprime_dvd hn.wk Prf.hyp0 atLevel.wk
  exact lt_irrefl one _ (lt_congr (.eqRefl one) equal (Order.succ_le_succ h1.wk))

/-- Any nonempty prefix of length at most M at level q*M! is exactly
one. The table and all three row clocks can be chosen independently. -/
theorem unit_prefix (A M q o c K p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count (modulus q M)))
    (hA : Γ ⊢[PRAAx] le one A) (hM : Γ ⊢[PRAAx] le A M) :
    Γ ⊢[PRAAx] shortPrefix A (modulus q M) o c K p a b u v den ≐ qone := by
  let Q := modulus q M
  let x := prefixData Q o c K p a b u v den
  have hQ := Common.pos_of_one_le (modulus_positive q M hq)
  have first := (source_row Q o c K p a b u v den zero hQ).eqTrans
    (ChangedLevelPrimeIdentity.prime_sample_one Q o c K p a b u v den hQ ho)
  refine (RetainedGaussianZeroTail.sum_without_zero_tail body one A x hA ?_).eqTrans
    (GaussianRationalFiniteSum.sum_singleton body x first qone_canonical)
  refine .allI (.impI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := le one i :: lt i (sh A) :: Γ.map Fm.shift
  let Q' := modulus (sh q) (sh M)
  have hi : Δ ⊢[PRAAx] lt i (sh M) := le_trans Prf.hyp1 (Order.shift_le hM).wk.wk
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk.wk
  have hQ' := Common.pos_of_one_le (modulus_positive (sh q) (sh M) hq')
  have ho' : Γ.map Fm.shift ⊢[PRAAx] lt (sh o) (count Q') := by
    simpa only [Q',sh,Fm.shift,Syn.shift,subst_lt,subst_count,subst_modulus] using ho.shift
  have hz := source_sample_zero Q' (sh o) (sh c) (succ i) hQ' ho'.wk.wk
    (nonunit (sh q) (sh M) i hi Prf.hyp0)
  have row := source_row Q' (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i hQ'
  simpa only [Δ,Q',sh,i,Q,x,Syn.shift,subst_prefixData,subst_modulus,one,PTm.subst_succ,PTm.subst_zero] using
    row.eqTrans ((qmul_congr hz (.eqRefl _)).eqTrans (qmul_zero_left _))

/-- The actual order-zero name sample has no tail error at a factorial
level covering its defining finite cutoff. -/
theorem fractional_sample_one (s M q o a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count (modulus q M)))
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M) :
    Γ ⊢[PRAAx] ap2 RawCharacterFractionalLogName.nameF s
      (RawCharacterFractionalLogName.data (modulus q M) o a b u v den zero) ≐ qone := by
  let Q := modulus q M
  let A := stage (tailIndex s zero b) zero b
  let g := observationClock s zero b
  exact (RawCharacterFractionalLogName.sample_at s Q o a b u v den zero).eqTrans
    ((RawCharacterFractionalNameAgreement.zero_head A Q o (characterClock g) g g g a b u v den
      (modulus_positive q M hq)).eqTrans (unit_prefix A M q o (characterClock g) g g a b u v den
        hq ho (unit_positive _) hM))

/-- At any covering factorial level, multiplying the original name by
the named Euler correction gives a product observation within 4/2^s of one. -/
theorem product_near_one (s M q o a b u v den R stride : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b u v den R stride)
    (hStrict : Γ ⊢[PRAAx] lt b a) (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M) :
    Γ ⊢[PRAAx] distanceBounded (ap2 productF s (productData q (modulus q M) o a b u v den R stride))
      qone (num 4) (unit s) := by
  let Q := modulus q M
  let o' := changedIndex q Q o
  have hq := hs.andE₁
  have hQ := modulus_positive q M hq
  have hd : Γ ⊢[PRAAx] dvd q Q := dvd_of_eq' (Common.pos_of_one_le hq) (.eqRefl Q)
  have ho := (ChangedLevelExponentPacketValidity.changedIndex_live (Common.pos_of_one_le hq)
    (Common.pos_of_one_le hQ) hd hs.andE₂.andE₁).andE₁
  have target : Γ ⊢[PRAAx] RawCharacterStridedName.source Q o' a b u v den R stride :=
    .andI hQ (.andI ho hs.andE₂.andE₂)
  have p := cross_diagonal_at s (ChangedLevelNamedEulerQuotient.cross_agreement
    q Q o a b u v den R stride (Common.pos_of_one_le hQ) hd hs)
  have r := cross_diagonal_at s (RawCharacterFractionalNameAgreement.cross_agreement
    Q o' a b u v den R stride target hStrict)
  have eq := fractional_sample_one s M q o' a b u v den hq ho hM
  exact distance_congr (.eqRefl _) eq (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) (distance_symmetric _ _ _ _ (unit_positive s) p) r)

/-- The shared name clock and the internal factor-table clock are kept
explicit. The table correction is the original indexed product of the
fresh prime factors of the change of modulus. -/
theorem literal_product_near_one (s M q o a b u v den R stride : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b u v den R stride)
    (hStrict : Γ ⊢[PRAAx] lt b a) (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M) :
    let Q := modulus q M
    let m := quo Q q
    let x := sourceData q o a b u v den R stride
    let f := correctionData q Q o a b u v den
    let t := GaussianFastValueCut.exponent (multiplyModulus rawF correctionF x f) s
    let p := ChangedLevelCorrectionName.clock t q m
    let table := ChangedLevelNamedFactorTable.table p q m o a b u v den
    Γ ⊢[PRAAx] distanceBounded (qmul (ap2 rawF t x) (GaussianEulerCorrection.correction (q*m) table))
      qone (num 4) (unit s) := by
  intro Q m x f t p table
  have read := (multiply_at (Γ := Γ) rawF correctionF x f s).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have factor := ChangedLevelCorrectionName.name_at (Γ := Γ) t q m o a b u v den
  exact distance_congr (read.eqTrans (qmul_congr (.eqRefl _) factor)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (product_near_one s M q o a b u v den R stride hs hStrict hM)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FactorialLevelEulerProduct
