import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCharacterCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalUnitPermutation
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! The Fourier coefficient of the original odd prime character is
exactly that character times its actual cofinal Gauss sample. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussFourier

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open CharacterRootObservation (rootSample subst_rootSample)
open ChangedLevelPrimeIdentity (root_at_zero)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalPermutationSum (mappedBody inst2_mappedBody)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaNativeCharacterProduct (prime_character_mul)
open TwistThetaOrdinaryCharacterCycle
  (charBody character_body_at complete_character_sum prime_character_unit_square prime_character_zero)
open TwistThetaOrdinaryGaussCorrelation (prime_character_mod)
open TwistThetaOrdinaryGaussRows (gaussBody gaussEntry gaussSum gauss_entry_at subst_gaussEntry)
open UnitResiduePermutation (mulBody mul_body_at sum_permutation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P p k : PTm n) : PTm n := pairT (pairT P k) p
ipra_subst data

def modulus : PTm 1 := fstT (fstT (var 0))
def multiplier : PTm 1 := sndT (fstT (var 0))

def nativeGaussBody : PTm 2 := gaussEntry (fstT (fstT (var 1))) (sndT (var 1)) (var 0)
def frequencyBody : PTm 2 :=
  let d := var 1
  let P := fstT (fstT d)
  let k := sndT (fstT d)
  qmul (primeCharacter P (var 0)) (rootSample (sndT d) P (rem (k*var 0) P))
def frequency (P p k : PTm n) : PTm n := sum frequencyBody P (data P p k)

theorem frequency_at (P p k a : PTm n) :
    Γ ⊢[PRAAx] inst2 frequencyBody a (data P p k) ≐ qmul (primeCharacter P a) (rootSample p P (rem (k*a) P)) := by
  simp only [frequencyBody, data, rem, inst2, subst_qmul, subst_primeCharacter, subst_rootSample, subst_fstT, subst_sndT, subst_ap2,
    PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let e := fst_pair (Γ := Γ) (pairT P k) p
  ipra_congr (qmul (primeCharacter (var 0) (var 3))
    (rootSample (var 1) (var 0) (rem (var 2*var 3) (var 0))) : PTm 4)
    with [e.fstE, snd_pair _ _, e.sndE, .eqRefl a] using [subst_qmul, subst_primeCharacter, subst_rootSample]

private theorem native_gauss_at (P p k a : PTm n) :
    Γ ⊢[PRAAx] inst2 nativeGaussBody a (data P p k) ≐ gaussEntry P p a := by
  simp only [nativeGaussBody, data, inst2, subst_gaussEntry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (gaussEntry (var 0) (var 1) (var 2) : PTm 3)
    with [(fst_pair (Γ := Γ) (pairT P k) p).fstE, snd_pair _ _, .eqRefl a] using [subst_gaussEntry]

private theorem modulus_at (P p k : PTm n) : Γ ⊢[PRAAx] inst1 modulus (data P p k) ≐ P := by
  simp only [inst1, modulus, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
  exact (fst_pair (Γ := Γ) (pairT P k) p).fstE

private theorem multiplier_at (P p k : PTm n) : Γ ⊢[PRAAx] inst1 multiplier (data P p k) ≐ k := by
  simp only [inst1, multiplier, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  exact (fst_pair (Γ := Γ) (pairT P k) p).sndE

def reindexedGauss : PTm 2 := mappedBody nativeGaussBody (mulBody multiplier modulus)

private theorem reindexed_at (P p k a : PTm n) :
    Γ ⊢[PRAAx] inst2 reindexedGauss a (data P p k) ≐ gaussEntry P p (rem (k*a) P) := by
  let d := data P p k
  have index : Γ ⊢[PRAAx] inst2 (mulBody multiplier modulus) a d ≐ rem (k*a) P := by
    rw [mul_body_at]
    exact congrAp2 remF (congrMul (multiplier_at P p k) (.eqRefl a)) (modulus_at P p k)
  change Γ ⊢[PRAAx] inst2 reindexedGauss a d ≐ _
  rw [reindexedGauss, inst2_mappedBody]
  exact (congrInst2 nativeGaussBody index (.eqRefl d)).eqTrans (native_gauss_at P p k _)

set_option maxHeartbeats 800000 in
private theorem unit_reindex (P p k : PTm n)
    (hP : Γ ⊢[PRAAx] le two P) (unit : Γ ⊢[PRAAx] gcd k P ≐ one) :
    Γ ⊢[PRAAx] sum reindexedGauss P (data P p k) ≐ gaussSum P p := by
  let d := data P p k
  have read := modulus_at (Γ := Γ) P p k
  have kRead := multiplier_at (Γ := Γ) P p k
  have gcdRead : Γ ⊢[PRAAx] gcd (inst1 multiplier d) (inst1 modulus d) ≐ gcd k P := by
    simpa only [inst2, LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd', Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] using congrInst2 (gcd (var 0) (var 1) : PTm 2) kRead read
  have newSum := (sum_index_congr reindexedGauss read.eqSymm (.eqRefl d)).eqTrans
    ((sum_permutation nativeGaussBody multiplier modulus d (le_congr (.eqRefl _) read.eqSymm hP)
      (gcdRead.eqTrans unit)).eqTrans (sum_index_congr nativeGaussBody read (.eqRefl d)))
  refine newSum.eqTrans ?_
  change Γ ⊢[PRAAx] sum nativeGaussBody P d ≐ sum gaussBody P (pairT P p)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_ha] using [d, Syn.shift, subst_data, subst_pairT]
  ipra_scope a sh Δ
  exact (native_gauss_at (sh P) (sh p) (sh k) a).eqTrans (gauss_entry_at (sh P) (sh p) a).eqSymm

private theorem frequency_mul_row (P p k a : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] qmul (primeCharacter P k) (inst2 frequencyBody a (data P p k)) ≐
      inst2 reindexedGauss a (data P p k) := by
  let b := rem (k*a) P
  let w := rootSample p P b
  have hP := le_trans Common.one_le_two hp.andE₁
  have part := (prime_character_mul P k a hp odd).eqTrans (prime_character_mod P (k*a) hP).eqSymm
  have root : Γ ⊢[PRAAx] rootSample p P b ≐ rootSample p P (rem b P) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p, .eqRefl P, (Division.rem_idempotent (Common.pos_of_one_le hP)).eqSymm] using [subst_rootSample]
  exact (qmul_congr (.eqRefl _) (frequency_at P p k a)).eqTrans
    ((qmul_associative _ _ w).eqSymm.eqTrans ((qmul_congr part root).eqTrans (reindexed_at P p k a).eqSymm))

set_option maxHeartbeats 800000 in
/-- The unit Fourier identity uses only exact multiplication and
reindexing on the actual residue interval. -/
theorem unit_frequency (P p k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (unit : Γ ⊢[PRAAx] gcd k P ≐ one) :
    Γ ⊢[PRAAx] frequency P p k ≐ qmul (gaussSum P p) (primeCharacter P k) := by
  let d := data P p k
  let X := primeCharacter P k
  let Y := frequency P p k
  let τ := gaussSum P p
  have rows : Γ ⊢[PRAAx] sum (multiplyBody frequencyBody) P (pairT X d) ≐ sum reindexedGauss P d := by
    ipra_qsum_congr [_ha] with [hp, odd]
      using [X, d, subst_primeCharacter, subst_data, LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, par]
    ipra_scope a sh Δ
    simpa only [X, sh, a, Syn.shift, subst_primeCharacter] using
      frequency_mul_row (sh P) (sh p) (sh k) a hp odd
  have mul : Γ ⊢[PRAAx] qmul X Y ≐ τ :=
    (sum_multiply frequencyBody X P d).eqSymm.eqTrans (rows.eqTrans (unit_reindex P p k hp.andE₁ unit))
  have twice : Γ ⊢[PRAAx] qmul X (qmul X Y) ≐ Y :=
    (qmul_associative X X Y).eqSymm.eqTrans ((qmul_congr (prime_character_unit_square P k hp unit) (.eqRefl Y)).eqTrans
      ((qmul_commutative qone Y).eqTrans (qmul_one_right Y (sum_canonical _ _ _))))
  exact twice.eqSymm.eqTrans ((qmul_congr (.eqRefl X) mul).eqTrans (qmul_commutative X τ))

private theorem nonunit_remainder (P k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (nonunit : Γ ⊢[PRAAx] neg (gcd k P ≐ one)) : Γ ⊢[PRAAx] rem k P ≐ zero := by
  let a := rem k P
  have pos := Common.pos_of_two_le hp.andE₁
  have bounded := (div_mod_at (x := k) pos).andE₂
  ipra_cases (eq_or_ne a zero) as [yes, no] with [hp, nonunit, pos, bounded]
  · exact yes
  · have positive := LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero no
    have read := Common.pos_of_one_le positive
    have unit := qo_unit_succ (y := pred a) hp (lt_congr read (.eqRefl _) bounded)
    exact .botE _ (nonunit.impE ((gcd_rem pos k).eqSymm.eqTrans ((congrGcd read (.eqRefl P)).eqTrans unit)))

private theorem nonunit_frequency (P p k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (nonunit : Γ ⊢[PRAAx] neg (gcd k P ≐ one)) :
    Γ ⊢[PRAAx] frequency P p k ≐ qzero := by
  let d := data P p k
  have hP := le_trans Common.one_le_two hp.andE₁
  have atZero := nonunit_remainder P k hp nonunit
  have rows : Γ ⊢[PRAAx] frequency P p k ≐ sum charBody P P := by
    unfold frequency
    ipra_qsum_congr [_ha] with [hP, atZero] using [d, subst_data, subst_ap2]
    ipra_scope a sh Δ
    let Q := sh P
    let j := sh k
    have pos := Common.pos_of_one_le hP
    have remZero := (rem_mul_congr2 pos (atZero.eqTrans (rem_zero Q).eqSymm) (.eqRefl (rem a Q))).eqTrans
      ((congrAp2 remF (zero_mul a) (.eqRefl Q)).eqTrans (rem_zero Q))
    have phase : Δ ⊢[PRAAx] rootSample (sh p) Q (rem (j*a) Q) ≐ qone := by
      refine (?_ : Δ ⊢[PRAAx] rootSample (sh p) Q (rem (j*a) Q) ≐ rootSample (sh p) Q zero).eqTrans
        (root_at_zero (sh p) Q hP)
      have eq : Δ ⊢[PRAAx] rootSample (sh p) Q (rem (j*a) Q) ≐ rootSample (sh p) Q zero := by
        let hp0 := Syn.shift p
        have e : Δ ⊢[PRAAx] rem (j*a) Q ≐ zero := remZero
        ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl hp0, .eqRefl Q, e] using [subst_rootSample]
      exact eq
    have read := (frequency_at (Γ := Δ) Q (sh p) j a).eqTrans (qmul_congr (.eqRefl _) phase)
    rw [character_body_at]
    exact read.eqTrans (qmul_one_right _ (RationalGaussianEmbedding.embed_canonical _))
  exact rows.eqTrans (complete_character_sum P hp odd)

/-- All frequencies of the ordinary quadratic twist satisfy the exact
character multiplier identity at the original sampled Gauss phase. -/
theorem ordinary_fourier_identity (P p k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] frequency P p k ≐ qmul (gaussSum P p) (primeCharacter P k) := by
  ipra_cases (eq_or_ne (gcd k P) one) as [unit, nonunit] with [hp, odd]
  · exact unit_frequency P p k hp odd unit
  · exact (nonunit_frequency P p k hp odd nonunit).eqTrans
      (((qmul_congr (.eqRefl _) (prime_character_zero P k hp nonunit)).eqTrans (qmul_zero_right _)).eqSymm)

#print axioms unit_frequency
#print axioms ordinary_fourier_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussFourier
