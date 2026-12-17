import IPRADerivations.Algebra.FiniteSeries.TowerHenselLifts
import IPRADerivations.Algebra.FiniteSeries.FourierFirstBlock
import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteSeries.RootSeparation
import IPRADerivations.Algebra.PolynomialWords.DivUnique
import IPRADerivations.Foundations.RadixUniqueness

/-! # Prescribed Monic Polynomials, Unconditional `Φ₅` over `𝔽₃`, and 4-Site Tower Roots

Constructive specialization of the generic monic tower machinery to prescribed
polynomials `f₀(T) = w + T^a` (`monicWordSeq`) and unconditionally to the
degree-4 cyclotomic polynomial `Φ₅(T) = 1 + T + T^2 + T^3 + T^4` over `𝔽₃`
(`p = 3, H = 5, d = φ(5) = 4`), with zero `GRH` imports:

1. **Section 1 (`monicWordSeq`)**: builds the sequence `[digit p f 0, ..., digit p f (a-1), 1, 0, ...]`
   of length `N`, proves its low/top/high entry equations and residue-relation recovery
   `monic_word_seq_generator_relation` (`generatorRelation p a (residueVector p a A) = f`
   when `f < p^a`), plus wrappers for Hensel lifting and tower separation.
2. **Section 2 (Unconditional `Φ₅(T)` over `𝔽₃`)**: sets `w₅ := 40` (`1 + 3 + 9 + 27 < 81 = 3^4`)
   and `s₅ := 21` (`T + 2 T^2`), and derives `Φ₅(w) = 0`, `w^5 = 1`, `separatedPowers` of `w`
   of order `5` (`1 - w^j` invertible via `2 + (w^j)^2 + 2 (w^j)^3`), Frobenius `w^(3^(4t)) = w`,
   and separability `(Φ₅)'(w) · s₅(w) = 1` unconditionally in `k = 𝔽₃[w]/(Φ₅)`.
3. **Section 3 (Unconditional 4-Site Witness & Tower Roots for `p = 3, H = 5`)**: discharges
   all residue-field and norm hypotheses in `four_site_asymmetry_p3_H5`,
   `four_site_not_scalar_p3_H5`, `tower_e_root_of_unity` / `tower_e_separated_powers`,
   and `tower_root_of_unity_embed`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (scalarVector subst_scalarVector scalar_vector_at negativePower)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues (labels unitAction)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three le4_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (pneg psmul psmul_coef pneg_low pneg_neg four_congr smulProg subst_four)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueRepack (packResidueVector
  subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open MonicCoefficients (unit_basis generator_power generator_vector coordinate_basis_sum
  coordinate_basis_at monic_unit_action)

/-! ## Section 1: Prescribed Monic Polynomial Sequence (`monicWordSeq`) -/

section MonicWordSeq

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Entry body for a monic degree-`a` word `f + X^a` over `ℤ/p`:
returns `digit p f i` for `i < a`, `1` for `i = a`, and `0` for `i > a`. -/
def monicWordSeqBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let a := sndT (fstT (var 1))
  let f := sndT (var 1)
  select (eqb (var 0) a) (select (sg (monus a (var 0))) zero (digit p f (var 0))) one

/-- Length-`N` coefficient sequence of `f + X^a` with `f < p^a`. -/
def monicWordSeq (p a f N : PTm n) : PTm n :=
  sequence monicWordSeqBody N (pairT (pairT p a) f)
ipra_subst monicWordSeq [subst_sequence]

theorem monic_word_seq_at (p a f N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (monicWordSeq p a f N) i ≐
      select (eqb i a) (select (sg (monus a i)) zero (digit p f i)) one := by
  refine (sequence_decode monicWordSeqBody hi).eqTrans ?_
  ipra_eval [monicWordSeqBody, subst_select, subst_eqb, sg, PTm.subst_monus, subst_digit]

theorem monic_word_seq_low (p a f N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hia : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] entry (monicWordSeq p a f N) i ≐ digit p f i := by
  refine (monic_word_seq_at p a f N i hi).eqTrans ?_
  refine (select_zero (eqb i a) _ one (eqb_zero_of_lt hia)).eqTrans ?_
  exact select_one _ zero (digit p f i) (Common.sg_of_one_le (Common.one_le_monus_of_lt i a hia))

theorem monic_word_seq_top (p a f N : PTm n) (haN : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] entry (monicWordSeq p a f N) a ≐ one :=
  (monic_word_seq_at p a f N a haN).eqTrans (select_one (eqb a a) _ one (eqb_of_eq (.eqRefl a)))

theorem monic_word_seq_high (p a f N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hai : Γ ⊢[PRAAx] lt a i) :
    Γ ⊢[PRAAx] entry (monicWordSeq p a f N) i ≐ zero := by
  refine (monic_word_seq_at p a f N i hi).eqTrans ?_
  refine (select_zero (eqb i a) _ one (eqb_zero_of_gt hai)).eqTrans ?_
  exact select_zero _ zero (digit p f i) ((Common.congrSg (le_of_lt hai)).eqTrans sg_zero)

theorem monic_word_seq_high_dvd (p a f N q : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift (monicWordSeq p a f N)) (var 0))) := by
  ipra_enter [hi, hai] using [subst_monicWordSeq, subst_entry, dvd]
  exact (congrAp2 remF (monic_word_seq_high _ _ _ _ _ hi hai) (.eqRefl _)).eqTrans (rem_zero _)

@[simp] private theorem subst_residueVector_7h {m : ℕ} (σ : Fin n → PTm m) (p a A : PTm n) :
    Syn.subst σ (residueVector p a A) =
      residueVector (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ A) := by
  simp only [residueVector, subst_scalarVector, PTm.subst_pred]

/-- Recover the prescribed word `f < p^a` from `generatorRelation p a (residueVector p a (monicWordSeq p a f N))`. -/
theorem monic_word_seq_generator_relation (p a f N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (haN : Γ ⊢[PRAAx] lt a N) (hf : Γ ⊢[PRAAx] lt f (pw p a)) :
    Γ ⊢[PRAAx] generatorRelation p a (residueVector p a (monicWordSeq p a f N)) ≐ f := by
  let A := monicWordSeq p a f N
  let W := packResidueVector p a (residueVector p a A)
  let V := pneg p (a + a) f
  have hW : Γ ⊢[PRAAx] lt W (pw p a) := pack_residue_vector_lt p a _ hp
  have hV : Γ ⊢[PRAAx] lt V (pw p a) := pneg_low hp hf (le_add_right a a)
  have hWV : Γ ⊢[PRAAx] W ≐ V := by
    refine eq_of_digits p a W V hp hW hV ?_
    let Δ := lt (var 0) (Syn.shift a) :: Γ.map Fm.shift
    let p' : PTm (n + 1) := Syn.shift p
    let a' : PTm (n + 1) := Syn.shift a
    let f' : PTm (n + 1) := Syn.shift f
    let N' : PTm (n + 1) := Syn.shift N
    let l : PTm (n + 1) := var 0
    have hl : Δ ⊢[PRAAx] lt l a' := Prf.hyp0
    have hp' : Δ ⊢[PRAAx] le one p' := (Order.shift_one_le hp).wk
    have haN' : Δ ⊢[PRAAx] lt a' N' := (Order.shift_lt haN).wk
    have posp' := Common.pos_of_one_le hp'
    have hpred_eq : Δ ⊢[PRAAx] pred p' ≐ monus p' (succ zero) :=
      (Common.monus_of_eq (posp'.eqTrans ((succ_eq_add_one (pred p')).eqTrans (add_comm (pred p') one)))).eqSymm
    have hW_at : Δ ⊢[PRAAx] digit p' (Syn.shift W) l ≐
        rem (pred p' * digit p' f' l) p' := by
      have hWsh : Syn.shift W = packResidueVector p' a' (residueVector p' a' (monicWordSeq p' a' f' N')) := by
        simp only [W, A, p', a', f', N', Syn.shift, subst_packResidueVector, subst_residueVector_7h, subst_monicWordSeq]
      rw [hWsh]
      refine (pack_residue_vector_at p' a' _ l hp' hl).eqTrans ?_
      have hs := scalar_vector_at (Γ := Δ) p' a' (pred p') (monicWordSeq p' a' f' N') l hl
      have hlow := monic_word_seq_low p' a' f' N' l (lt_of_lt_of_le hl (le_of_lt haN')) hl
      refine (congrAp2 remF (hs.eqTrans (congrAp2 remF (congrMul (.eqRefl _) hlow) (.eqRefl p')))
        (.eqRefl p')).eqTrans ?_
      exact Division.rem_idempotent posp'
    have hV_at : Δ ⊢[PRAAx] digit p' (Syn.shift V) l ≐
        rem (monus p' (succ zero) * digit p' f' l) p' := by
      have hVsh : Syn.shift V = pneg p' (a' + a') f' := by
        simp only [V, pneg, psmul, p', a', f', Syn.shift, subst_four,
          PTm.subst_add, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      rw [hVsh]
      exact psmul_coef p' (a' + a') (monus p' (succ zero)) f' hp' (lt_of_lt_of_le hl (le_add_right a' a'))
    exact hW_at.eqTrans ((congrAp2 remF (congrMul hpred_eq (.eqRefl _)) (.eqRefl p')).eqTrans hV_at.eqSymm)
  have hpneg_congr : Γ ⊢[PRAAx] pneg p (a + a) W ≐ pneg p (a + a) V :=
    four_congr smulProg (.eqRefl p) (.eqRefl (a + a)) (.eqRefl _) hWV
  have hf_big : Γ ⊢[PRAAx] lt f (pw p (a + a)) :=
    lt_of_lt_of_le hf (pw_le_pw_exp hp (le_add_right a a))
  exact hpneg_congr.eqTrans (pneg_neg p (a + a) f hp hf_big)

/-- Same recovery for `substitutionVector p a N (monicWordSeq p a f N) one (coeffZero p a)`. -/
theorem monic_word_seq_generator_relation_one [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients] (p a f N : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] le two a)
    (haN : Γ ⊢[PRAAx] lt a N) (hf : Γ ⊢[PRAAx] lt f (pw p a)) :
    Γ ⊢[PRAAx] generatorRelation p a (substitutionVector p a N (monicWordSeq p a f N) one (coeffZero p a)) ≐ f :=
  (generatorRelation_one_eq_residue p a N (monicWordSeq p a f N) hp ha (le_of_lt haN)).eqTrans
    (monic_word_seq_generator_relation p a f N (le_trans Common.one_le_two hp) haN hf)

section MonicWordSeqWrappers

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem coeff_unit_rel_congr_7h (q F R R' S : PTm n) (h : Γ ⊢[PRAAx] R ≐ R') :
    Γ ⊢[PRAAx] coeffUnit q F R S ≐ coeffUnit q F R' S := by
  ipra_rw [h] using [subst_coeffUnit]

/-- Lift `separatedPowers` along `E = (ℤ/q)[w]/(f₀)` for a prescribed monic word sequence `A := monicWordSeq p a f N`. -/
theorem monic_word_seq_e_separated_powers (p k f N a S0 T0 H H_inv Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N) (hf : Γ ⊢[PRAAx] lt f (pw p a))
    (hH : Γ ⊢[PRAAx] le one H) (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (sep_k : Γ ⊢[PRAAx] separatedPowers p a f T0 Z_k H) :
    let A := monicWordSeq p a f N
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let w0 := coeffScale q a one Z_k
    let Z_E := nthRootIter q a R0 S0 (coeffUnit q a R0 S0) H w0 (coeffScale q a H_inv w0) k
    Γ ⊢[PRAAx] separatedPowers q a R0 S0 Z_E H := by
  intro A q R0 w0 Z_E
  have hrel := monic_word_seq_generator_relation p a f N (le_trans Common.one_le_two hp) haN hf
  have sep' : Γ ⊢[PRAAx] separatedPowers p a (generatorRelation p a (residueVector p a A)) T0 Z_k H := by
    ipra_rw [hrel] using [subst_separatedPowers]
    exact sep_k
  exact tower_e_separated_powers p k N A a S0 T0 H H_inv Z_k hp hk ha (le_of_lt haN) hH hHinv sep'

/-- Embed `Z_k` from `k = (ℤ/p)[ȳ]/(f₀)` into `𝒜'` for a prescribed monic word sequence `A := monicWordSeq p a f N`. -/
theorem monic_word_seq_root_of_unity_embed
    (p k f F G N D I E a S S0 T T₀ U0 V S₂ s m_frob H H_inv Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N) (hf : Γ ⊢[PRAAx] lt f (pw p a))
    (inv :
      let A := monicWordSeq p a f N
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let A := monicWordSeq p a f N
      Γ ⊢[PRAAx] coeffMul p a f T₀ (packedDeriv p a f T₀ (basis p a one) (succ a) A)
          (packedEval p a f T₀ (basis p a one) a s) ≐ coeffUnit p a f T₀)
    (hm : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hFrob : Γ ⊢[PRAAx] coeffPower p a f T₀ (basis p a one) (pw p m_frob) ≐ basis p a one)
    (hH : Γ ⊢[PRAAx] le one H) (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (sep_k : Γ ⊢[PRAAx] separatedPowers p a f T₀ Z_k H) :
    let A := monicWordSeq p a f N
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let w0 := coeffScale q a one Z_k
    let Z_E := nthRootIter q a R0 S0 (coeffUnit q a R0 S0) H w0 (coeffScale q a H_inv w0) k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let Z_𝒜 := packedEval q F R S W a Z_E
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) ⋏
      coeffScale q F one Z_𝒜 ≐ Z_𝒜 ⋏
      coeffPower q F R S Z_𝒜 H ≐ coeffUnit q F R S ⋏
      separatedPowers q F R S Z_𝒜 H ⋏
      inst2 (composeBody projectBody packedEvalBody) Z_𝒜 xI ≐ packedEval p G rI T wI a Z_k := by
  intro A q R0 w0 Z_E R u0 W Z_𝒜 rI xI wI
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hrel := monic_word_seq_generator_relation p a f N posp haN hf
  have hrel_one := monic_word_seq_generator_relation_one p a f N h2p ha haN hf
  have hA1 : Γ ⊢[PRAAx] entry A a ≐ one := monic_word_seq_top p a f N haN
  have high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))) := monic_word_seq_high_dvd p a f N q
  let r1_sub := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  have sepk' : Γ ⊢[PRAAx] coeffMul p a r1_sub T₀ (packedDeriv p a r1_sub T₀ (basis p a one) (succ a) A)
      (packedEval p a r1_sub T₀ (basis p a one) a s) ≐ coeffUnit p a r1_sub T₀ := by
    have hmul : Γ ⊢[PRAAx] coeffMul p a r1_sub T₀ (packedDeriv p a r1_sub T₀ (basis p a one) (succ a) A)
        (packedEval p a r1_sub T₀ (basis p a one) a s) ≐
        coeffMul p a f T₀ (packedDeriv p a f T₀ (basis p a one) (succ a) A)
          (packedEval p a f T₀ (basis p a one) a s) := by
      ipra_rw [hrel_one] using [subst_coeffMul, subst_packedDeriv, subst_packedEval]
    exact hmul.eqTrans (sepk.eqTrans (coeff_unit_rel_congr_7h p a r1_sub f T₀ hrel_one).eqSymm)
  have hFrob' : Γ ⊢[PRAAx] coeffPower p a r1_sub T₀ (basis p a one) (pw p m_frob) ≐ basis p a one := by
    ipra_rw [hrel_one] using [subst_coeffPower]
    exact hFrob
  have sep_k' : Γ ⊢[PRAAx] separatedPowers p a (generatorRelation p a (residueVector p a A)) T₀ Z_k H := by
    ipra_rw [hrel] using [subst_separatedPowers]
    exact sep_k
  exact tower_root_of_unity_embed p k F G N A D I E a S S0 T T₀ U0 V S₂ s m_frob H H_inv Z_k
    hp hk hF hFD size hG hGI hI hIE ha haN hA1 high inv sepk' hm hFrob' hH hHinv sep_k'

end MonicWordSeqWrappers

end MonicWordSeq

/-! ## Section 2: Unconditional `Φ₅(T) = 1 + T + T^2 + T^3 + T^4` over `𝔽₃` -/

section CyclotomicFive

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `w₅ = 1 + 3 + 9 + 27 = 40`, encoding `1 + T + T^2 + T^3` in base `3`. -/
def cyclotomic5Word : PTm n := num 40

/-- Coefficient sequence of `Φ₅(T) = 1 + T + T^2 + T^3 + T^4` modulo `3`, of length `N`. -/
def cyclotomic5Seq (N : PTm n) : PTm n := monicWordSeq three four (num 40) N
ipra_subst cyclotomic5Seq [subst_monicWordSeq]

/-- Inverse `s₅(w) = w + 2 w^2` of `(Φ₅)'(w) = 1 + 2w + w^3` in `𝔽₃[w]/(Φ₅)`, encoded as `21 = 0 + 1·3 + 2·9`. -/
def cyclotomic5SepWord : PTm n := num 21

def cyclotomic5SepSeq : PTm n := digitRows three four (num 21)
ipra_subst cyclotomic5SepSeq [subst_digitRows]

private theorem two_eq_num2 : Γ ⊢[PRAAx] (two : PTm n) ≐ num 2 := by
  apply deriveNat; ipra_simps; norm_num

private theorem three_eq_num3 : Γ ⊢[PRAAx] (three : PTm n) ≐ num 3 := by
  apply deriveNat; ipra_simps; norm_num

private theorem four_eq_num4 : Γ ⊢[PRAAx] (four : PTm n) ≐ num 4 := by
  apply deriveNat; ipra_simps; norm_num

private theorem num_lt_of_lt (a b : ℕ) (h : a < b) : Γ ⊢[PRAAx] lt (num a : PTm n) (num b) :=
  OrderTactics.num_le_num (a := a + 1) (b := b) h

private theorem rem_numeral (a b : ℕ) (hb : b ≥ 1) :
    Γ ⊢[PRAAx] rem (num a : PTm n) (num b) ≐ num (a % b) := by
  have hb_succ : Γ ⊢[PRAAx] (num b : PTm n) ≐ succ (num (b - 1)) := by
    cases b with
    | zero => omega
    | succ _ => exact .eqRefl _
  have heq : Γ ⊢[PRAAx] (num a : PTm n) ≐ num b * num (a / b) + num (a % b) := by
    apply deriveNat; ipra_simps; rw [← Nat.cast_mul, ← Nat.cast_add]
    exact congrArg Nat.cast (Nat.div_add_mod a b).symm
  have hlt : Γ ⊢[PRAAx] lt (num (a % b) : PTm n) (num b) :=
    num_lt_of_lt (a % b) b (Nat.mod_lt a hb)
  exact (div_mod_unique_at hb_succ heq hlt).andE₂

private theorem digit_numeral (a w i : ℕ) (ha : a ≥ 1) :
    Γ ⊢[PRAAx] digit (num a : PTm n) (num w) (num i) ≐ num ((w / a ^ i) % a) := by
  have hpw : Γ ⊢[PRAAx] pw (num a : PTm n) (num i) ≐ num (a ^ i) := pw_numeral a i
  have hp_pos : a ^ i ≥ 1 := Nat.one_le_pow i a ha
  have hp_succ : Γ ⊢[PRAAx] (num (a ^ i) : PTm n) ≐ succ (num (a ^ i - 1)) := by
    generalize hm : a ^ i = m at hp_pos ⊢
    cases m with
    | zero => omega
    | succ _ => exact .eqRefl _
  have hdiv : Γ ⊢[PRAAx] (num w : PTm n) ≐ num (a ^ i) * num (w / a ^ i) + num (w % a ^ i) := by
    apply deriveNat; ipra_simps; rw [← Nat.cast_mul, ← Nat.cast_add]
    exact congrArg Nat.cast (Nat.div_add_mod w (a ^ i)).symm
  have hrl : Γ ⊢[PRAAx] lt (num (w % a ^ i) : PTm n) (num (a ^ i)) :=
    num_lt_of_lt _ _ (Nat.mod_lt w hp_pos)
  have hquo : Γ ⊢[PRAAx] quo (num w : PTm n) (pw (num a) (num i)) ≐ num (w / a ^ i) :=
    (congrAp2 quoF (.eqRefl _) hpw).eqTrans (div_mod_unique_at hp_succ hdiv hrl).andE₁
  exact (congrAp2 remF hquo (.eqRefl _)).eqTrans (rem_numeral (w / a ^ i) a ha)

theorem cyclotomic5_word_lt : Γ ⊢[PRAAx] lt (num 40 : PTm n) (pw three four) := by
  have hpw : Γ ⊢[PRAAx] pw (three : PTm n) four ≐ num 81 :=
    (congrAp2 powF four_eq_num4 three_eq_num3).eqTrans (pw_numeral 3 4)
  exact lt_congr (.eqRefl _) hpw.eqSymm (num_lt_of_lt 40 81 (by omega))

theorem cyclotomic5_digit_eq_one (i : PTm n) (hi : Γ ⊢[PRAAx] lt i four) :
    Γ ⊢[PRAAx] digit three (num 40) i ≐ one := by
  have digit_eq (k_nat : ℕ) (hk_val : (40 / 3 ^ k_nat) % 3 = 1) {Γc : List (Fm PTm n)}
      (hik : Γc ⊢[PRAAx] i ≐ num k_nat) :
      Γc ⊢[PRAAx] digit three (num 40) i ≐ one :=
    (congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF hik three_eq_num3)) three_eq_num3).eqTrans
      ((digit_numeral 3 40 k_nat (by omega)).eqTrans (by rw [hk_val]; exact .eqRefl _))
  refine .orE (zero_or_succ i) (digit_eq 0 (by decide) Prf.hyp0) ?_
  refine .orE (zero_or_succ (pred i)) (digit_eq 1 (by decide) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0))) ?_
  refine .orE (zero_or_succ (pred (pred i)))
    (digit_eq 2 (by decide) (Prf.hyp2.eqTrans (congrSucc (Prf.hyp1.eqTrans (congrSucc Prf.hyp0))))) ?_
  refine .orE (zero_or_succ (pred (pred (pred i))))
    (digit_eq 3 (by decide)
      (Prf.hyp3.eqTrans (congrSucc (Prf.hyp2.eqTrans (congrSucc (Prf.hyp1.eqTrans (congrSucc Prf.hyp0))))))) ?_
  have hi4 : ((pred (pred (pred i)) ≐ succ (pred (pred (pred (pred i))))) ::
      (pred (pred i) ≐ succ (pred (pred (pred i)))) :: (pred i ≐ succ (pred (pred i))) ::
      (i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] le four i :=
    le_congr (.eqRefl four)
      (Prf.hyp3.eqTrans (congrSucc (Prf.hyp2.eqTrans (congrSucc (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)))))).eqSymm
      (Common.succ_le_succ (Common.succ_le_succ (Common.succ_le_succ
        (Common.succ_le_succ (zero_le (pred (pred (pred (pred i)))))))))
  exact le_lt_absurd _ hi4 hi.wk.wk.wk.wk

theorem cyclotomic5_seq_at (N i : PTm n) (hN : Γ ⊢[PRAAx] lt four N) (hi : Γ ⊢[PRAAx] lt i (num 5)) :
    Γ ⊢[PRAAx] entry (cyclotomic5Seq N) i ≐ one := by
  refine .orE (lt_or_le i four) ?_ ?_
  · have hlt_iN : (lt i four :: Γ) ⊢[PRAAx] lt i N :=
      lt_of_lt_of_le Prf.hyp0 (le_of_lt hN.wk)
    exact (monic_word_seq_low three four (num 40) N i hlt_iN Prf.hyp0).eqTrans
      (cyclotomic5_digit_eq_one i Prf.hyp0)
  · have hle_num4 : Γ ⊢[PRAAx] succ four ≐ num 5 := .eqRefl _
    have hlt_succ : (le four i :: Γ) ⊢[PRAAx] lt i (succ four) :=
      lt_congr (.eqRefl i) hle_num4.wk.eqSymm hi.wk
    have hia : (le four i :: Γ) ⊢[PRAAx] i ≐ four :=
      le_antisymm (Order.le_of_lt_succ hlt_succ) Prf.hyp0
    exact (entry_congr (.eqRefl _) hia).eqTrans (monic_word_seq_top three four (num 40) N hN.wk)

theorem cyclotomic5_sep_digits :
    Γ ⊢[PRAAx]
      entry (cyclotomic5SepSeq : PTm n) zero ≐ zero ⋏
      entry (cyclotomic5SepSeq : PTm n) one ≐ one ⋏
      entry (cyclotomic5SepSeq : PTm n) two ≐ two ⋏
      entry (cyclotomic5SepSeq : PTm n) three ≐ zero := by
  have sep_at (k_nat v_nat : ℕ) (hk4 : k_nat < 4) (hv : (21 / 3 ^ k_nat) % 3 = v_nat) :
      Γ ⊢[PRAAx] entry (cyclotomic5SepSeq : PTm n) (num k_nat) ≐ num v_nat := by
    have hlt4 : Γ ⊢[PRAAx] lt (num k_nat : PTm n) four :=
      lt_congr (.eqRefl _) four_eq_num4.eqSymm (num_lt_of_lt k_nat 4 hk4)
    refine (digit_rows_at three (num 21) hlt4).eqTrans ?_
    exact (congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF (.eqRefl _) three_eq_num3))
      three_eq_num3).eqTrans ((digit_numeral 3 21 k_nat (by omega)).eqTrans (by rw [hv]; exact .eqRefl _))
  exact .andI (sep_at 0 0 (by omega) (by decide))
    (.andI (sep_at 1 1 (by omega) (by decide))
      (.andI (sep_at 2 2 (by omega) (by decide))
        (sep_at 3 0 (by omega) (by decide))))

theorem cyclotomic5_rel_eq (N : PTm n) (hN : Γ ⊢[PRAAx] lt four N) :
    Γ ⊢[PRAAx] generatorRelation three four (residueVector three four (cyclotomic5Seq N)) ≐ num 40 :=
  monic_word_seq_generator_relation three four (num 40) N
    (le_trans Common.one_le_two (le_succ_self two)) hN cyclotomic5_word_lt

section Cyclotomic5Algebra

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem coeff_power_one_scale (q F R S A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffPower q F R S A k) ≐ coeffPower q F R S A k := by
  have posq := le_trans Common.one_le_two hq
  refine .orE (zero_or_succ k) ?_ ?_
  · have hz : ((k ≐ zero) :: Γ) ⊢[PRAAx] k ≐ zero := Prf.hyp0
    have hp := coeff_power_zero (Γ := (k ≐ zero) :: Γ) q F R S A
    have hu := coeff_unit_one (Γ := (k ≐ zero) :: Γ) q F R S hq.wk hF.wk hR.wk
    have hpow : ((k ≐ zero) :: Γ) ⊢[PRAAx] coeffPower q F R S A k ≐ coeffUnit q F R S :=
      (coeff_power_congr q F R S (.eqRefl A) hz).eqTrans hp
    exact (scalar_right_congr q F one hpow).eqTrans (hu.eqTrans hpow.eqSymm)
  · have hs : ((k ≐ succ (pred k)) :: Γ) ⊢[PRAAx] k ≐ succ (pred k) := Prf.hyp0
    have hp := coeff_power_succ (Γ := (k ≐ succ (pred k)) :: Γ) q F R S A (pred k)
    have hpow : ((k ≐ succ (pred k)) :: Γ) ⊢[PRAAx]
        coeffPower q F R S A k ≐ coeffMul q F R S (coeffPower q F R S A (pred k)) A :=
      (coeff_power_congr q F R S (.eqRefl A) hs).eqTrans hp
    exact (scalar_right_congr q F one hpow).eqTrans
      ((one_product q F R S _ A posq.wk).eqTrans hpow.eqSymm)

omit [MonicCoefficients] [CoordinateCoefficients] in
private theorem mod3_scale_zero (F A : PTm n) :
    Γ ⊢[PRAAx] coeffScale three F three A ≐ coeffZero three F :=
  ModularCoefficients.coeff_scale_dvd three F three A
    (le_trans Common.one_le_two (le_succ_self two))
    (dvd_self' (Common.pos_of_one_le (le_trans Common.one_le_two (le_succ_self two))))

omit [MonicCoefficients] [CoordinateCoefficients] in
private theorem mod3_scale_two_add_one (F A : PTm n) (hA : Γ ⊢[PRAAx] coeffScale three F one A ≐ A) :
    Γ ⊢[PRAAx] coeffAdd three F A (coeffScale three F two A) ≐ coeffZero three F := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_trans Common.one_le_two (le_succ_self two)
  have h12 : Γ ⊢[PRAAx] (one : PTm n) + two ≐ three := by apply deriveNat; ipra_simps; norm_num
  have hs : Γ ⊢[PRAAx] coeffScale three F (one + two) A ≐ coeffScale three F three A := by
    ipra_rw [h12] using [subst_coeffScale]
  exact (sum_congr three F hA.eqSymm (.eqRefl _)).eqTrans
    ((scalar_add_vec three F one two A p3).eqSymm.eqTrans
      (hs.eqTrans (mod3_scale_zero F A)))

omit [MonicCoefficients] [CoordinateCoefficients] in
private theorem mod3_scale_four (F A : PTm n) (hA : Γ ⊢[PRAAx] coeffScale three F one A ≐ A) :
    Γ ⊢[PRAAx] coeffScale three F four A ≐ A := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_trans Common.one_le_two (le_succ_self two)
  have h31 : Γ ⊢[PRAAx] (four : PTm n) ≐ three + one := by apply deriveNat; ipra_simps; norm_num
  have hs : Γ ⊢[PRAAx] coeffScale three F four A ≐
      coeffAdd three F (coeffScale three F three A) (coeffScale three F one A) := by
    ipra_rw [h31] using [subst_coeffScale]
    exact scalar_add_vec three F three one A p3
  exact hs.eqTrans ((sum_congr three F (mod3_scale_zero F A) hA).eqTrans
    (coeff_zero_add_of_red three F A p3 hA))

omit [MonicCoefficients] [CoordinateCoefficients] in
private theorem mod3_scale_two_add_two (F A : PTm n) (hA : Γ ⊢[PRAAx] coeffScale three F one A ≐ A) :
    Γ ⊢[PRAAx] coeffAdd three F (coeffScale three F two A) (coeffScale three F two A) ≐ A := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_trans Common.one_le_two (le_succ_self two)
  have h22 : Γ ⊢[PRAAx] (two : PTm n) + two ≐ four := by apply deriveNat; ipra_simps; norm_num
  have hs : Γ ⊢[PRAAx] coeffScale three F (two + two) A ≐ coeffScale three F four A := by
    ipra_rw [h22] using [subst_coeffScale]
  exact (scalar_add_vec three F two two A p3).eqSymm.eqTrans (hs.eqTrans (mod3_scale_four F A hA))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem le_one_four : Γ ⊢[PRAAx] le one (four : PTm n) :=
  le_trans Common.one_le_two (le_trans (le_succ_self two) (le_succ_self three))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem le_two_four : Γ ⊢[PRAAx] le two (four : PTm n) :=
  le_trans (le_succ_self two) (le_succ_self three)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem le_one_three : Γ ⊢[PRAAx] le one (three : PTm n) :=
  le_trans Common.one_le_two (le_succ_self two)

omit [ModularCoefficients] in
theorem cyclotomic5_w4_eq (N S₀ : PTm n) (hN : Γ ⊢[PRAAx] lt four N) :
    let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
    let w : PTm n := basis three four one
    let S_sum : PTm n := coeffAdd three four
      (coeffAdd three four (basis three four zero) (basis three four one))
      (coeffAdd three four (basis three four two) (basis three four three))
    Γ ⊢[PRAAx] coeffPower three four r1 S₀ w four ≐ coeffScale three four two S_sum := by
  intro r1 w S_sum
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have ha4 : Γ ⊢[PRAAx] le two (four : PTm n) := le_two_four
  let B := residueVector three four (cyclotomic5Seq N)
  have hgen := generator_vector three four S₀ B hp3 ha4
  have hsum := (coordinate_basis_sum three four B hp3).eqSymm
  have hB_at (j : ℕ) (hj : j < 4) : Γ ⊢[PRAAx] entry B (num j) ≐ two := by
    have hlt : Γ ⊢[PRAAx] lt (num j : PTm n) four :=
      lt_congr (.eqRefl _) four_eq_num4.eqSymm (num_lt_of_lt j 4 hj)
    have hs := scalar_vector_at (Γ := Γ) three four (pred three) (cyclotomic5Seq N) (num j) hlt
    have he := cyclotomic5_seq_at N (num j) hN (num_lt_of_lt j 5 (by omega))
    have hpred3 : Γ ⊢[PRAAx] pred three ≐ two := pred_succ two
    have hmul : Γ ⊢[PRAAx] pred three * entry (cyclotomic5Seq N) (num j) ≐ num 2 :=
      (congrMul hpred3 he).eqTrans ((Common.mul_one_right two).eqTrans two_eq_num2)
    exact hs.eqTrans ((congrAp2 remF hmul three_eq_num3).eqTrans
      ((rem_numeral 2 3 (by omega)).eqTrans two_eq_num2.eqSymm))
  have t (j : ℕ) (hj : j < 4) :
      Γ ⊢[PRAAx] inst2 FiniteAlgebra.basisSumBody (num j) (pairT three (pairT four B)) ≐
        coeffScale three four two (basis three four (num j)) :=
    (coordinate_basis_at three four B (num j)).eqTrans
      (scale_scalar_congr three four (basis three four (num j)) (hB_at j hj))
  have t3 : Γ ⊢[PRAAx] inst2 FiniteAlgebra.basisSumBody three (pairT three (pairT four B)) ≐
      coeffScale three four two (basis three four three) := by
    rw [show (three : PTm n) = succ two from rfl]
    refine (coordinate_basis_at three four B three).eqTrans ?_
    exact (scale_scalar_congr three four (basis three four three)
      ((entry_congr (.eqRefl B) three_eq_num3).eqTrans (hB_at 3 (by omega))))
  have u0 := coeff_sum_zero (Γ := Γ) FiniteAlgebra.basisSumBody three four (pairT three (pairT four B))
  have u1 := (coeff_sum_succ FiniteAlgebra.basisSumBody three four zero _).eqTrans
    (sum_congr three four u0 (t 0 (by omega)))
  have u2 := (coeff_sum_succ FiniteAlgebra.basisSumBody three four one _).eqTrans
    (sum_congr three four u1 (t 1 (by omega)))
  have u3 := (coeff_sum_succ FiniteAlgebra.basisSumBody three four two _).eqTrans
    (sum_congr three four u2 (t 2 (by omega)))
  have u4 := (coeff_sum_succ FiniteAlgebra.basisSumBody three four three _).eqTrans
    (sum_congr three four u3 t3)
  have h10 : Γ ⊢[PRAAx] coeffAdd three four (coeffZero three four)
      (coeffScale three four two (basis three four zero)) ≐
      coeffScale three four two (basis three four zero) :=
    zero_scalar three four two _ p3
  have hs01 : Γ ⊢[PRAAx] coeffAdd three four (coeffScale three four two (basis three four zero))
      (coeffScale three four two (basis three four one)) ≐
      coeffScale three four two (coeffAdd three four (basis three four zero) (basis three four one)) :=
    (scalar_sum_vec three four two _ _ p3).eqSymm
  have hs23 : Γ ⊢[PRAAx] coeffAdd three four (coeffScale three four two (basis three four two))
      (coeffScale three four two (basis three four three)) ≐
      coeffScale three four two (coeffAdd three four (basis three four two) (basis three four three)) :=
    (scalar_sum_vec three four two _ _ p3).eqSymm
  have hassoc : Γ ⊢[PRAAx]
      coeffAdd three four
        (coeffAdd three four
          (coeffAdd three four (coeffZero three four) (coeffScale three four two (basis three four zero)))
          (coeffScale three four two (basis three four one)))
        (coeffScale three four two (basis three four two)) ≐
      coeffAdd three four
        (coeffScale three four two (coeffAdd three four (basis three four zero) (basis three four one)))
        (coeffScale three four two (basis three four two)) :=
    sum_congr three four ((sum_congr three four h10 (.eqRefl _)).eqTrans hs01) (.eqRefl _)
  have u4' : Γ ⊢[PRAAx] coeffSum FiniteAlgebra.basisSumBody three four four (pairT three (pairT four B)) ≐
      coeffScale three four two S_sum :=
    u4.eqTrans ((sum_congr three four hassoc (.eqRefl _)).eqTrans
      ((add_assoc_vec three four _ _ _ p3).eqTrans
        ((sum_congr three four (.eqRefl _) hs23).eqTrans (scalar_sum_vec three four two _ _ p3).eqSymm)))
  exact hgen.eqTrans (hsum.eqTrans u4')

theorem cyclotomic5_sum_zero (N S₀ : PTm n) (hN : Γ ⊢[PRAAx] lt four N) :
    let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
    let w : PTm n := basis three four one
    let P := fun k : PTm n => coeffPower three four r1 S₀ w k
    Γ ⊢[PRAAx] coeffAdd three four
      (coeffAdd three four (coeffAdd three four (P zero) (P one))
        (coeffAdd three four (P two) (P three)))
      (P four) ≐ coeffZero three four := by
  intro r1 w P
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have ha4 : Γ ⊢[PRAAx] le two (four : PTm n) := le_two_four
  have h41 : Γ ⊢[PRAAx] le one (four : PTm n) := le_one_four
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ p3
  have gp (j : PTm n) (hj : Γ ⊢[PRAAx] lt j four) : Γ ⊢[PRAAx] P j ≐ basis three four j :=
    generator_power three four r1 S₀ j hp3 ha4 hr1 hj
  have redP (k : PTm n) : Γ ⊢[PRAAx] coeffScale three four one (P k) ≐ P k :=
    coeff_power_one_scale three four r1 S₀ w k hp3 h41 hr1
  let S_sum : PTm n := coeffAdd three four
    (coeffAdd three four (basis three four zero) (basis three four one))
    (coeffAdd three four (basis three four two) (basis three four three))
  have hS_pow : Γ ⊢[PRAAx]
      coeffAdd three four (coeffAdd three four (P zero) (P one)) (coeffAdd three four (P two) (P three)) ≐
      S_sum :=
    sum_congr three four
      (sum_congr three four (gp zero le_one_four) (gp one le_two_four))
      (sum_congr three four (gp two (le_succ_self three)) (gp three (le_refl four)))
  have hS_red : Γ ⊢[PRAAx] coeffScale three four one S_sum ≐ S_sum := by
    have hp_red := coeff_scale_one_add three four _ _ p3
      (coeff_scale_one_add three four _ _ p3 (redP zero) (redP one))
      (coeff_scale_one_add three four _ _ p3 (redP two) (redP three))
    ipra_rw [hS_pow] at hp_red using [subst_coeffScale]
    exact hp_red
  exact (sum_congr three four hS_pow (cyclotomic5_w4_eq N S₀ hN)).eqTrans
    (mod3_scale_two_add_one four S_sum hS_red)

private def sum5 (F A0 A1 A2 A3 A4 : PTm n) : PTm n :=
  coeffAdd three F (coeffAdd three F (coeffAdd three F A0 A1) (coeffAdd three F A2 A3)) A4

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem sum5_congr (F : PTm n) {A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 : PTm n}
    (h0 : Γ ⊢[PRAAx] A0 ≐ B0) (h1 : Γ ⊢[PRAAx] A1 ≐ B1)
    (h2 : Γ ⊢[PRAAx] A2 ≐ B2) (h3 : Γ ⊢[PRAAx] A3 ≐ B3)
    (h4 : Γ ⊢[PRAAx] A4 ≐ B4) :
    Γ ⊢[PRAAx] sum5 F A0 A1 A2 A3 A4 ≐ sum5 F B0 B1 B2 B3 B4 :=
  sum_congr three F (sum_congr three F (sum_congr three F h0 h1) (sum_congr three F h2 h3)) h4

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem sum5_scale (F c A0 A1 A2 A3 A4 : PTm n) :
    Γ ⊢[PRAAx] coeffScale three F c (sum5 F A0 A1 A2 A3 A4) ≐
      sum5 F (coeffScale three F c A0) (coeffScale three F c A1)
        (coeffScale three F c A2) (coeffScale three F c A3) (coeffScale three F c A4) := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  refine (scalar_sum_vec three F c _ _ p3).eqTrans ?_
  refine sum_congr three F ?_ (.eqRefl _)
  exact (scalar_sum_vec three F c _ _ p3).eqTrans
    (sum_congr three F (scalar_sum_vec three F c A0 A1 p3) (scalar_sum_vec three F c A2 A3 p3))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem sum5_add (F A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 : PTm n) :
    Γ ⊢[PRAAx] coeffAdd three F (sum5 F A0 A1 A2 A3 A4) (sum5 F B0 B1 B2 B3 B4) ≐
      sum5 F (coeffAdd three F A0 B0) (coeffAdd three F A1 B1) (coeffAdd three F A2 B2)
        (coeffAdd three F A3 B3) (coeffAdd three F A4 B4) := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  let SA := coeffAdd three F (coeffAdd three F A0 A1) (coeffAdd three F A2 A3)
  let SB := coeffAdd three F (coeffAdd three F B0 B1) (coeffAdd three F B2 B3)
  have htop : Γ ⊢[PRAAx] coeffAdd three F (coeffAdd three F SA A4) (coeffAdd three F SB B4) ≐
      coeffAdd three F (coeffAdd three F SA SB) (coeffAdd three F A4 B4) :=
    (add_assoc_vec three F SA A4 _ p3).eqTrans
      ((sum_congr three F (.eqRefl SA)
        ((add_assoc_vec three F A4 SB B4 p3).eqSymm.eqTrans
          ((sum_congr three F (add_comm_vec three F A4 SB) (.eqRefl B4)).eqTrans
            (add_assoc_vec three F SB A4 B4 p3)))).eqTrans
        (add_assoc_vec three F SA SB _ p3).eqSymm)
  have h4 (X0 X1 Y0 Y1 : PTm n) :
      Γ ⊢[PRAAx] coeffAdd three F (coeffAdd three F X0 X1) (coeffAdd three F Y0 Y1) ≐
        coeffAdd three F (coeffAdd three F X0 Y0) (coeffAdd three F X1 Y1) :=
    (add_assoc_vec three F X0 X1 _ p3).eqTrans
      ((sum_congr three F (.eqRefl X0)
        ((add_assoc_vec three F X1 Y0 Y1 p3).eqSymm.eqTrans
          ((sum_congr three F (add_comm_vec three F X1 Y0) (.eqRefl Y1)).eqTrans
            (add_assoc_vec three F Y0 X1 Y1 p3)))).eqTrans
        (add_assoc_vec three F X0 Y0 _ p3).eqSymm)
  exact htop.eqTrans (sum_congr three F
    ((h4 _ _ _ _).eqTrans (sum_congr three F (h4 A0 A1 B0 B1) (h4 A2 A3 B2 B3))) (.eqRefl _))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem sum5_swap12 (F A0 A1 A2 A3 A4 : PTm n) :
    Γ ⊢[PRAAx] sum5 F A0 A1 A2 A3 A4 ≐ sum5 F A0 A2 A1 A3 A4 := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  let hswap (X0 X1 X2 X3 : PTm n) :
      Γ ⊢[PRAAx] coeffAdd three F (coeffAdd three F X0 X1) (coeffAdd three F X2 X3) ≐
        coeffAdd three F (coeffAdd three F X0 X2) (coeffAdd three F X1 X3) :=
    (add_assoc_vec three F X0 X1 _ p3).eqTrans
      ((sum_congr three F (.eqRefl X0)
        ((add_assoc_vec three F X1 X2 X3 p3).eqSymm.eqTrans
          ((sum_congr three F (add_comm_vec three F X1 X2) (.eqRefl X3)).eqTrans
            (add_assoc_vec three F X2 X1 X3 p3)))).eqTrans
        (add_assoc_vec three F X0 X2 _ p3).eqSymm)
  exact sum_congr three F (hswap A0 A1 A2 A3) (.eqRefl A4)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem sum5_swap23 (F A0 A1 A2 A3 A4 : PTm n) :
    Γ ⊢[PRAAx] sum5 F A0 A1 A2 A3 A4 ≐ sum5 F A0 A1 A3 A2 A4 :=
  sum_congr three F (sum_congr three F (.eqRefl _) (add_comm_vec three F A2 A3)) (.eqRefl A4)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem sum5_swap34 (F A0 A1 A2 A3 A4 : PTm n) :
    Γ ⊢[PRAAx] sum5 F A0 A1 A2 A3 A4 ≐ sum5 F A0 A1 A2 A4 A3 := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  let AB := coeffAdd three F A0 A1
  refine (add_assoc_vec three F AB (coeffAdd three F A2 A3) A4 p3).eqTrans ?_
  refine Prf.eqTrans ?_ (add_assoc_vec three F AB (coeffAdd three F A2 A4) A3 p3).eqSymm
  exact sum_congr three F (.eqRefl AB)
    ((add_assoc_vec three F A2 A3 A4 p3).eqTrans
      ((sum_congr three F (.eqRefl A2) (add_comm_vec three F A3 A4)).eqTrans
        (add_assoc_vec three F A2 A4 A3 p3).eqSymm))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem sum5_assoc_right (F A0 A1 A2 A3 A4 : PTm n) :
    Γ ⊢[PRAAx] coeffAdd three F A0 (coeffAdd three F (coeffAdd three F A1 A2) (coeffAdd three F A3 A4)) ≐
      sum5 F A0 A1 A2 A3 A4 := by
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  refine (add_assoc_vec three F A0 (coeffAdd three F A1 A2) (coeffAdd three F A3 A4) p3).eqSymm.eqTrans ?_
  refine (sum_congr three F (add_assoc_vec three F A0 A1 A2 p3).eqSymm (.eqRefl _)).eqTrans ?_
  refine (add_assoc_vec three F (coeffAdd three F (coeffAdd three F A0 A1) A2) A3 A4 p3).eqSymm.eqTrans ?_
  exact sum_congr three F (add_assoc_vec three F (coeffAdd three F A0 A1) A2 A3 p3) (.eqRefl A4)

theorem cyclotomic5_pow5 (N S₀ : PTm n) (hN : Γ ⊢[PRAAx] lt four N) :
    let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
    let w : PTm n := basis three four one
    Γ ⊢[PRAAx] coeffPower three four r1 S₀ w (num 5) ≐ coeffUnit three four r1 S₀ := by
  intro r1 w
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have h41 : Γ ⊢[PRAAx] le one (four : PTm n) := le_one_four
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ p3
  let P := fun k : PTm n => coeffPower three four r1 S₀ w k
  have redP (k : PTm n) : Γ ⊢[PRAAx] coeffScale three four one (P k) ≐ P k :=
    coeff_power_one_scale three four r1 S₀ w k hp3 h41 hr1
  have hmul_zero : Γ ⊢[PRAAx] coeffMul three four r1 S₀
      (sum5 four (P zero) (P one) (P two) (P three) (P four)) w ≐ coeffZero three four :=
    (mul_pair_congr three four r1 S₀ (cyclotomic5_sum_zero N S₀ hN) (.eqRefl w)).eqTrans
      (empty_left_product three four r1 S₀ w)
  have hstep (k : PTm n) : Γ ⊢[PRAAx] coeffMul three four r1 S₀ (P k) w ≐ P (succ k) :=
    (coeff_power_succ three four r1 S₀ w k).eqSymm
  have hsucc4 : Γ ⊢[PRAAx] succ four ≐ num 5 := by apply deriveNat; ipra_simps; norm_num
  have hstep4 : Γ ⊢[PRAAx] coeffMul three four r1 S₀ (P four) w ≐ P (num 5) :=
    (hstep four).eqTrans (coeff_power_congr three four r1 S₀ (.eqRefl w) hsucc4)
  have hexp : Γ ⊢[PRAAx] coeffMul three four r1 S₀
      (sum5 four (P zero) (P one) (P two) (P three) (P four)) w ≐
      coeffAdd three four
        (coeffAdd three four (coeffAdd three four (P one) (P two)) (coeffAdd three four (P three) (P four)))
        (P (num 5)) :=
    (add_mul_vec three four r1 S₀ _ _ w p3).eqTrans
      (sum_congr three four
        ((add_mul_vec three four r1 S₀ _ _ w p3).eqTrans
          (sum_congr three four
            ((add_mul_vec three four r1 S₀ _ _ w p3).eqTrans (sum_congr three four (hstep zero) (hstep one)))
            ((add_mul_vec three four r1 S₀ _ _ w p3).eqTrans (sum_congr three four (hstep two) (hstep three)))))
        hstep4)
  let tail := coeffAdd three four (coeffAdd three four (P one) (P two)) (coeffAdd three four (P three) (P four))
  have htail_red : Γ ⊢[PRAAx] coeffScale three four one tail ≐ tail :=
    coeff_scale_one_add three four _ _ p3
      (coeff_scale_one_add three four _ _ p3 (redP one) (redP two))
      (coeff_scale_one_add three four _ _ p3 (redP three) (redP four))
  have hP5_side : Γ ⊢[PRAAx] coeffAdd three four (P (num 5)) tail ≐ coeffZero three four :=
    (add_comm_vec three four (P (num 5)) tail).eqTrans (hexp.eqSymm.eqTrans hmul_zero)
  have hP0_side : Γ ⊢[PRAAx] coeffAdd three four (P zero) tail ≐ coeffZero three four :=
    (sum5_assoc_right four (P zero) (P one) (P two) (P three) (P four)).eqTrans
      (cyclotomic5_sum_zero N S₀ hN)
  have heq : Γ ⊢[PRAAx] coeffAdd three four (P (num 5)) tail ≐ coeffAdd three four (P zero) tail :=
    hP5_side.eqTrans hP0_side.eqSymm
  have hcanc := coeff_cancel_right three four (P (num 5)) (P zero) tail p3 htail_red heq
  exact (coeff_add_zero_of_red three four (P (num 5)) p3 (redP (num 5))).eqSymm.eqTrans
    (hcanc.eqTrans ((coeff_add_zero_of_red three four (P zero) p3 (redP zero)).eqTrans
      (coeff_power_zero three four r1 S₀ w)))

/-- In `k = 𝔽₃[w]/(Φ₅)`, any reduced element `z` solving `1 + z + z^2 + z^3 + z^4 = 0`
has `1 - z` invertible via `D = 2 + z^2 + 2 z^3`. -/
theorem cyclotomic5_sep_of_sum_zero (N S₀ z : PTm n) (_hN : Γ ⊢[PRAAx] lt four N)
    (hz : Γ ⊢[PRAAx] coeffScale three four one z ≐ z)
    (hsum :
      let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
      let u := coeffUnit three four r1 S₀
      let Pz := fun k : PTm n => coeffPower three four r1 S₀ z k
      Γ ⊢[PRAAx] coeffAdd three four (coeffAdd three four (coeffAdd three four u z)
        (coeffAdd three four (Pz two) (Pz three))) (Pz four) ≐ coeffZero three four) :
    let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
    Γ ⊢[PRAAx] separatedFromOne three four r1 S₀ z := by
  intro r1
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have h41 : Γ ⊢[PRAAx] le one (four : PTm n) := le_one_four
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ p3
  let u := coeffUnit three four r1 S₀
  let z2 := coeffPower three four r1 S₀ z two
  let z3 := coeffPower three four r1 S₀ z three
  let z4 := coeffPower three four r1 S₀ z four
  have hu_red : Γ ⊢[PRAAx] coeffScale three four one u ≐ u := coeff_unit_one three four r1 S₀ hp3 h41 hr1
  have hz2_red : Γ ⊢[PRAAx] coeffScale three four one z2 ≐ z2 :=
    coeff_power_one_scale three four r1 S₀ z two hp3 h41 hr1
  have hz3_red : Γ ⊢[PRAAx] coeffScale three four one z3 ≐ z3 :=
    coeff_power_one_scale three four r1 S₀ z three hp3 h41 hr1
  have hzz2 : Γ ⊢[PRAAx] coeffMul three four r1 S₀ z z2 ≐ z3 :=
    (coeff_mul_comm three four r1 S₀ z z2 p3 h41).eqTrans (coeff_power_succ three four r1 S₀ z two).eqSymm
  have hzz3 : Γ ⊢[PRAAx] coeffMul three four r1 S₀ z z3 ≐ z4 :=
    (coeff_mul_comm three four r1 S₀ z z3 p3 h41).eqTrans (coeff_power_succ three four r1 S₀ z three).eqSymm
  let D := coeffAdd three four (coeffAdd three four (coeffScale three four two u) z2)
    (coeffScale three four two z3)
  have hD_red : Γ ⊢[PRAAx] coeffScale three four one D ≐ D :=
    coeff_scale_one_add three four _ _ p3
      (coeff_scale_one_add three four _ _ p3 (coeff_scale_one_scale three four two u p3) hz2_red)
      (coeff_scale_one_scale three four two z3 p3)
  have hzu : Γ ⊢[PRAAx] coeffMul three four r1 S₀ z (coeffScale three four two u) ≐
      coeffScale three four two z :=
    (coeff_scalar_right three four r1 S₀ two z u p3 h41).eqTrans
      (scalar_right_congr three four two (coeff_mul_unit_of_red three four r1 S₀ z hp3 h41 hr1 hz))
  have hz23 : Γ ⊢[PRAAx] coeffMul three four r1 S₀ z (coeffScale three four two z3) ≐
      coeffScale three four two z4 :=
    (coeff_scalar_right three four r1 S₀ two z z3 p3 h41).eqTrans (scalar_right_congr three four two hzz3)
  have hzD : Γ ⊢[PRAAx] coeffMul three four r1 S₀ z D ≐
      coeffAdd three four (coeffAdd three four (coeffScale three four two z) z3)
        (coeffScale three four two z4) :=
    (mul_add_vec three four r1 S₀ z _ _ p3).eqTrans
      (sum_congr three four ((mul_add_vec three four r1 S₀ z _ _ p3).eqTrans (sum_congr three four hzu hzz2)) hz23)
  have hu_rhs : Γ ⊢[PRAAx] coeffAdd three four u (coeffMul three four r1 S₀ z D) ≐
      sum5 four u (coeffScale three four two z) (coeffZero three four) z3 (coeffScale three four two z4) :=
    (sum_congr three four (.eqRefl u) hzD).eqTrans
      ((add_assoc_vec three four u (coeffAdd three four (coeffScale three four two z) z3)
        (coeffScale three four two z4) p3).eqSymm.eqTrans
        (sum_congr three four
          ((add_assoc_vec three four u (coeffScale three four two z) z3 p3).eqSymm.eqTrans
            (sum_congr three four (.eqRefl _) (coeff_zero_add_of_red three four z3 p3 hz3_red).eqSymm))
          (.eqRefl _)))
  have hD_sum5 : Γ ⊢[PRAAx] D ≐
      sum5 four (coeffScale three four two u) (coeffZero three four) z2
        (coeffScale three four two z3) (coeffZero three four) :=
    (coeff_add_zero_of_red three four D p3 hD_red).eqSymm.eqTrans
      (sum_congr three four
        ((add_assoc_vec three four (coeffScale three four two u) z2 (coeffScale three four two z3) p3).eqTrans
          (sum_congr three four
            (coeff_add_zero_of_red three four (coeffScale three four two u) p3
              (coeff_scale_one_scale three four two u p3)).eqSymm
            (.eqRefl _)))
        (.eqRefl _))
  have hscale_sum : Γ ⊢[PRAAx] coeffScale three four two (sum5 four u z z2 z3 z4) ≐ coeffZero three four := by
    have hs : Γ ⊢[PRAAx] sum5 four u z z2 z3 z4 ≐ coeffZero three four := hsum
    ipra_rw [hs] using [subst_coeffScale]
    exact scalar_zero_vec three four two
  have hadd_zero : Γ ⊢[PRAAx] D ≐
      coeffAdd three four D (coeffScale three four two (sum5 four u z z2 z3 z4)) :=
    (coeff_add_zero_of_red three four D p3 hD_red).eqSymm.eqTrans
      (sum_congr three four (.eqRefl D) hscale_sum.eqSymm)
  have hbig : Γ ⊢[PRAAx] coeffAdd three four D (coeffScale three four two (sum5 four u z z2 z3 z4)) ≐
      sum5 four u (coeffScale three four two z) (coeffZero three four) z3 (coeffScale three four two z4) :=
    (sum_congr three four hD_sum5 (sum5_scale four two u z z2 z3 z4)).eqTrans
      ((sum5_add four _ _ _ _ _ _ _ _ _ _).eqTrans
        (sum5_congr four
          (mod3_scale_two_add_two four u hu_red)
          (coeff_zero_add_of_red three four _ p3 (coeff_scale_one_scale three four two z p3))
          (mod3_scale_two_add_one four z2 hz2_red)
          (mod3_scale_two_add_two four z3 hz3_red)
          (coeff_zero_add_of_red three four _ p3 (coeff_scale_one_scale three four two z4 p3))))
  exact separated_from_inverse three four r1 S₀ z D (hadd_zero.eqTrans (hbig.eqTrans hu_rhs.eqSymm))

private theorem cyclotomic5_sep_from_perm (N S₀ z : PTm n) (hN : Γ ⊢[PRAAx] lt four N)
    (hz : Γ ⊢[PRAAx] coeffScale three four one z ≐ z)
    (a1 a2 a3 a4 : ℕ)
    (hperm : [a1, a2, a3, a4] = [1, 2, 3, 4] ∨ [a1, a2, a3, a4] = [2, 4, 1, 3] ∨
             [a1, a2, a3, a4] = [3, 1, 4, 2] ∨ [a1, a2, a3, a4] = [4, 3, 2, 1])
    (h1 : let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
          let w : PTm n := basis three four one
          Γ ⊢[PRAAx] coeffPower three four r1 S₀ z one ≐ coeffPower three four r1 S₀ w (num a1))
    (h2 : let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
          let w : PTm n := basis three four one
          Γ ⊢[PRAAx] coeffPower three four r1 S₀ z two ≐ coeffPower three four r1 S₀ w (num a2))
    (h3 : let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
          let w : PTm n := basis three four one
          Γ ⊢[PRAAx] coeffPower three four r1 S₀ z three ≐ coeffPower three four r1 S₀ w (num a3))
    (h4 : let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
          let w : PTm n := basis three four one
          Γ ⊢[PRAAx] coeffPower three four r1 S₀ z four ≐ coeffPower three four r1 S₀ w (num a4)) :
    let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
    Γ ⊢[PRAAx] separatedFromOne three four r1 S₀ z := by
  intro r1
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  let w : PTm n := basis three four one
  let u : PTm n := coeffUnit three four r1 S₀
  let P := fun k : PTm n => coeffPower three four r1 S₀ w k
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have h41 : Γ ⊢[PRAAx] le one (four : PTm n) := le_one_four
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ p3
  have hz1 : Γ ⊢[PRAAx] z ≐ coeffPower three four r1 S₀ z one :=
    (coeff_power_one_of_red three four r1 S₀ z hp3 h41 hr1 hz).eqSymm
  have hsum_w : Γ ⊢[PRAAx] sum5 four u (P one) (P two) (P three) (P four) ≐ coeffZero three four :=
    (sum5_congr four (coeff_power_zero three four r1 S₀ w).eqSymm (.eqRefl _) (.eqRefl _)
      (.eqRefl _) (.eqRefl _)).eqTrans (cyclotomic5_sum_zero N S₀ hN)
  have hsum_z : Γ ⊢[PRAAx] sum5 four u z (coeffPower three four r1 S₀ z two)
      (coeffPower three four r1 S₀ z three) (coeffPower three four r1 S₀ z four) ≐
      coeffZero three four := by
    have hcongr := sum5_congr four (.eqRefl u) (hz1.eqTrans h1) h2 h3 h4
    refine hcongr.eqTrans ?_
    rcases hperm with h | h | h | h <;> simp only [List.cons.injEq, and_true] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
    · exact hsum_w
    · exact ((sum5_swap23 four u (P two) (P four) (P one) (P three)).eqTrans
        ((sum5_swap12 four u (P two) (P one) (P four) (P three)).eqTrans
          (sum5_swap34 four u (P one) (P two) (P four) (P three)))).eqTrans hsum_w
    · exact ((sum5_swap12 four u (P three) (P one) (P four) (P two)).eqTrans
        ((sum5_swap34 four u (P one) (P three) (P four) (P two)).eqTrans
          (sum5_swap23 four u (P one) (P three) (P two) (P four)))).eqTrans hsum_w
    · exact ((sum5_swap12 four u (P four) (P three) (P two) (P one)).eqTrans
        ((sum5_swap34 four u (P three) (P four) (P two) (P one)).eqTrans
          ((sum5_swap23 four u (P three) (P four) (P one) (P two)).eqTrans
            ((sum5_swap12 four u (P three) (P one) (P four) (P two)).eqTrans
              ((sum5_swap34 four u (P one) (P three) (P four) (P two)).eqTrans
                (sum5_swap23 four u (P one) (P three) (P two) (P four))))))).eqTrans hsum_w
  exact cyclotomic5_sep_of_sum_zero N S₀ z hN hz hsum_z

private theorem cyclotomic5_sep_k (N S₀ : PTm n) (hN : Γ ⊢[PRAAx] lt four N) (k_nat : ℕ)
    (hk : k_nat = 1 ∨ k_nat = 2 ∨ k_nat = 3 ∨ k_nat = 4) :
    let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
    let w : PTm n := basis three four one
    Γ ⊢[PRAAx] separatedFromOne three four r1 S₀ (coeffPower three four r1 S₀ w (num k_nat)) := by
  intro r1 w
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have h41 : Γ ⊢[PRAAx] le one (four : PTm n) := le_one_four
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ p3
  have hz := coeff_power_one_scale three four r1 S₀ w (num k_nat) hp3 h41 hr1
  have hpow5 := cyclotomic5_pow5 N S₀ hN
  have hmul_pow (m : ℕ) : Γ ⊢[PRAAx]
      coeffPower three four r1 S₀ (coeffPower three four r1 S₀ w (num k_nat)) (num m) ≐
      coeffPower three four r1 S₀ w (num ((k_nat * m) % 5)) := by
    have h1 := (coeff_power_mul three four r1 S₀ w (num k_nat) (num m) hp3 h41 hr1).eqSymm
    have hm_eq : Γ ⊢[PRAAx] num k_nat * num m ≐ num (k_nat * m) := by apply deriveNat; ipra_simps; norm_cast
    have hrem_lhs : Γ ⊢[PRAAx] rem (num k_nat * num m : PTm n) (num 5) ≐ num ((k_nat * m) % 5) :=
      (congrAp2 remF hm_eq (.eqRefl _)).eqTrans (rem_numeral (k_nat * m) 5 (by omega))
    have hrem_rhs : Γ ⊢[PRAAx] rem (num ((k_nat * m) % 5) : PTm n) (num 5) ≐ num ((k_nat * m) % 5) := by
      simpa only [Nat.mod_mod] using rem_numeral (Γ := Γ) (n := n) ((k_nat * m) % 5) 5 (by omega)
    exact h1.eqTrans (root_power_eq three four r1 S₀ w (num 5) (num k_nat * num m) (num ((k_nat * m) % 5))
      hpow5 (hrem_lhs.eqTrans hrem_rhs.eqSymm))
  rcases hk with rfl | rfl | rfl | rfl
  · exact cyclotomic5_sep_from_perm N S₀ _ hN hz 1 2 3 4 (Or.inl rfl)
      (hmul_pow 1) (hmul_pow 2) (hmul_pow 3) (hmul_pow 4)
  · exact cyclotomic5_sep_from_perm N S₀ _ hN hz 2 4 1 3 (Or.inr (Or.inl rfl))
      (hmul_pow 1) (hmul_pow 2) (hmul_pow 3) (hmul_pow 4)
  · exact cyclotomic5_sep_from_perm N S₀ _ hN hz 3 1 4 2 (Or.inr (Or.inr (Or.inl rfl)))
      (hmul_pow 1) (hmul_pow 2) (hmul_pow 3) (hmul_pow 4)
  · exact cyclotomic5_sep_from_perm N S₀ _ hN hz 4 3 2 1 (Or.inr (Or.inr (Or.inr rfl)))
      (hmul_pow 1) (hmul_pow 2) (hmul_pow 3) (hmul_pow 4)

/-- Unconditional `separatedPowers` of order `5` for `w = basis 3 4 1` in `k = 𝔽₃[w]/(Φ₅)`. -/
theorem cyclotomic5_separated_powers (N S₀ : PTm n) (hN : Γ ⊢[PRAAx] lt four N) :
    let r1 := generatorRelation three four (residueVector three four (cyclotomic5Seq N))
    Γ ⊢[PRAAx] separatedPowers three four r1 S₀ (basis three four one) (num 5) := by
  unfold separatedPowers
  refine .andI (cyclotomic5_pow5 N S₀ hN) ?_
  ipra_enter [hj, hne] with [hN] using [subst_separatedFromOne, subst_coeffPower, subst_generatorRelation,
    subst_residueVector_7h, subst_cyclotomic5Seq, subst_basis, neg]
  ipra_scope j sh Δ shifting [N, S₀]
  have hle_num4 : Δ ⊢[PRAAx] succ four ≐ num 5 := by apply deriveNat; ipra_simps; norm_num
  have hle4 : Δ ⊢[PRAAx] le j four :=
    Order.le_of_lt_succ (lt_congr (.eqRefl j) hle_num4.eqSymm hj)
  have hsep_k {Γc : List (Fm PTm (n + 1))} (k_nat : ℕ)
      (hk : k_nat = 1 ∨ k_nat = 2 ∨ k_nat = 3 ∨ k_nat = 4)
      (hN' : Γc ⊢[PRAAx] lt four N') (hj_eq : Γc ⊢[PRAAx] j ≐ num k_nat) :
      Γc ⊢[PRAAx] separatedFromOne three four
        (generatorRelation three four (residueVector three four (cyclotomic5Seq N')))
        S₀' (coeffPower three four
          (generatorRelation three four (residueVector three four (cyclotomic5Seq N')))
          S₀' (basis three four one) j) := by
    have hbase := cyclotomic5_sep_k (Γ := Γc) N' S₀' hN' k_nat hk
    ipra_rw [hj_eq] using [subst_separatedFromOne, subst_coeffPower]
    exact hbase
  refine .orE (le4_cases hle4) ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_)))
  · exact .botE _ (hne.wk.impE Prf.hyp0)
  · exact hsep_k 1 (Or.inl rfl) hN.wk.wk Prf.hyp0
  · exact hsep_k 2 (Or.inr (Or.inl rfl)) hN.wk.wk.wk Prf.hyp0
  · exact hsep_k 3 (Or.inr (Or.inr (Or.inl rfl))) hN.wk.wk.wk.wk Prf.hyp0
  · exact hsep_k 4 (Or.inr (Or.inr (Or.inr rfl))) hN.wk.wk.wk.wk Prf.hyp0

/-- Frobenius iterates fix the 5th root `w` in `k = 𝔽₃[w]/(Φ₅)`: `w^(3^(4t)) = w`. -/
theorem cyclotomic5_frobenius_pow (N T₀ t : PTm n) (hN : Γ ⊢[PRAAx] lt four N) :
    let A := cyclotomic5Seq N
    let r1_sub := generatorRelation three four (substitutionVector three four N A one (coeffZero three four))
    Γ ⊢[PRAAx] coeffPower three four r1_sub T₀ (basis three four one) (pw three (four * t)) ≐
      basis three four one := by
  intro A r1_sub
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have ha4 : Γ ⊢[PRAAx] le two (four : PTm n) := le_two_four
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  have hrem_exp : Γ ⊢[PRAAx] rem (pw three (four * t)) (num 5) ≐ rem one (num 5) := by
    have hind : Γ ⊢[PRAAx] rem (pw three (four * t)) (num 5) ≐ one := by
      ipra_induct t using [rem, pw]
      · exact (congrAp2 remF ((congrAp2 powF (mul_zero four) (.eqRefl _)).eqTrans (pw_zero three))
          (.eqRefl _)).eqTrans (rem_numeral (Γ := Γ) (n := n) 1 5 (by omega))
      · ipra_step [ih] using [rem, pw]
        ipra_scope k sh Δ_step
        have hpos5 : Δ_step ⊢[PRAAx] (num 5 : PTm (n + 1)) ≐ succ (pred (num 5)) :=
          (congrSucc (pred_succ four)).eqSymm
        have hmul : Δ_step ⊢[PRAAx] pw three (four * succ k) ≐ pw three (four * k) * pw three four :=
          (congrAp2 powF (mul_succ four k) (.eqRefl three)).eqTrans (pw_add three (four * k) four)
        have hpw81 : Δ_step ⊢[PRAAx] pw (three : PTm (n + 1)) four ≐ num 81 :=
          (congrAp2 powF four_eq_num4 three_eq_num3).eqTrans (pw_numeral 3 4)
        have h81 : Δ_step ⊢[PRAAx] rem (pw (three : PTm (n + 1)) four) (num 5) ≐ one :=
          (congrAp2 remF hpw81 (.eqRefl _)).eqTrans (rem_numeral (Γ := Δ_step) (n := n + 1) 81 5 (by omega))
        have hrem1 : Δ_step ⊢[PRAAx] one ≐ rem one (num 5) :=
          (rem_numeral (Γ := Δ_step) (n := n + 1) 1 5 (by omega)).eqSymm
        exact (congrAp2 remF hmul (.eqRefl _)).eqTrans
          ((rem_mul_congr_both hpos5 (ih.eqTrans hrem1) (h81.eqTrans hrem1)).eqTrans
            ((congrAp2 remF (one_mul one) (.eqRefl _)).eqTrans
              (rem_numeral (Γ := Δ_step) (n := n + 1) 1 5 (by omega))))
    exact hind.eqTrans (rem_numeral (Γ := Γ) (n := n) 1 5 (by omega)).eqSymm
  let r1 := generatorRelation three four (residueVector three four A)
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ p3
  have hr_eq : Γ ⊢[PRAAx] r1_sub ≐ r1 :=
    generatorRelation_one_eq_residue three four N A hp3 ha4 (le_of_lt hN)
  have hpow5 := cyclotomic5_pow5 N T₀ hN
  have hmain : Γ ⊢[PRAAx] coeffPower three four r1 T₀ (basis three four one) (pw three (four * t)) ≐
      basis three four one :=
    (root_power_eq three four r1 T₀ (basis three four one) (num 5) (pw three (four * t)) one
      hpow5 hrem_exp).eqTrans
      (generator_power three four r1 T₀ one hp3 ha4 hr1 le_two_four)
  ipra_rw [hr_eq] using [subst_coeffPower]
  exact hmain

/-- Unconditional separability `(Φ₅)'(w) · s₅(w) = 1` in `k = 𝔽₃[w]/(Φ₅)` at `s₅ = 21` (`w + 2 w^2`). -/
theorem cyclotomic5_separable (N T₀ : PTm n) (hN : Γ ⊢[PRAAx] lt four N) :
    let A := cyclotomic5Seq N
    let r1_sub := generatorRelation three four (substitutionVector three four N A one (coeffZero three four))
    Γ ⊢[PRAAx] coeffMul three four r1_sub T₀
        (packedDeriv three four r1_sub T₀ (basis three four one) (num 5) A)
        (packedEval three four r1_sub T₀ (basis three four one) four cyclotomic5SepSeq) ≐
      coeffUnit three four r1_sub T₀ := by
  intro A r1_sub
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have ha4 : Γ ⊢[PRAAx] le two (four : PTm n) := le_two_four
  have h41 : Γ ⊢[PRAAx] le one (four : PTm n) := le_one_four
  have p3 : Γ ⊢[PRAAx] le one (three : PTm n) := le_one_three
  let r1 := generatorRelation three four (residueVector three four A)
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw three four) := generator_relation_lt three four _ p3
  have hr_eq : Γ ⊢[PRAAx] r1_sub ≐ r1 :=
    generatorRelation_one_eq_residue three four N A hp3 ha4 (le_of_lt hN)
  let w : PTm n := basis three four one
  let u : PTm n := coeffUnit three four r1 T₀
  let P := fun k : PTm n => coeffPower three four r1 T₀ w k
  have redP (k : PTm n) : Γ ⊢[PRAAx] coeffScale three four one (P k) ≐ P k :=
    coeff_power_one_scale three four r1 T₀ w k hp3 h41 hr1
  have hu_red : Γ ⊢[PRAAx] coeffScale three four one u ≐ u := coeff_unit_one three four r1 T₀ hp3 h41 hr1
  have hA_at (j : ℕ) (hj : j < 5) : Γ ⊢[PRAAx] entry A (num j) ≐ one :=
    cyclotomic5_seq_at N (num j) hN (num_lt_of_lt j 5 hj)
  have hA3 : Γ ⊢[PRAAx] entry A three ≐ one :=
    (entry_congr (.eqRefl A) three_eq_num3).eqTrans (hA_at 3 (by omega))
  have hA4 : Γ ⊢[PRAAx] entry A four ≐ one :=
    (entry_congr (.eqRefl A) four_eq_num4).eqTrans (hA_at 4 (by omega))
  have hd0 := packed_deriv_zero (Γ := Γ) three four r1 T₀ w A
  have hd1 : Γ ⊢[PRAAx] packedDeriv three four r1 T₀ w one A ≐ coeffZero three four :=
    (packed_deriv_succ three four r1 T₀ w zero A).eqTrans
      ((sum_congr three four hd0
        ((scale_scalar_congr three four _ (zero_mul _)).eqTrans (coeff_scale_zero three four _ p3))).eqTrans
        (empty_add_empty three four))
  have hd2' : Γ ⊢[PRAAx] packedDeriv three four r1 T₀ w two A ≐ u :=
    (packed_deriv_succ three four r1 T₀ w one A).eqTrans
      ((sum_congr three four hd1
        ((scale_scalar_congr three four _ ((congrMul (.eqRefl one) (hA_at 1 (by omega))).eqTrans (one_mul one))).eqTrans
          ((scalar_right_congr three four one
            ((coeff_power_congr three four r1 T₀ (.eqRefl w) (pred_succ zero)).eqTrans
              (coeff_power_zero three four r1 T₀ w))).eqTrans hu_red))).eqTrans
        (coeff_zero_add_of_red three four u p3 hu_red))
  have hd3 := (packed_deriv_succ three four r1 T₀ w two A).eqTrans
    (sum_congr three four hd2'
      ((scale_scalar_congr three four _ ((congrMul (.eqRefl two) (hA_at 2 (by omega))).eqTrans (Common.mul_one_right two))).eqTrans
        (scalar_right_congr three four two (coeff_power_congr three four r1 T₀ (.eqRefl w) (pred_succ one)))))
  have hd4' : Γ ⊢[PRAAx] packedDeriv three four r1 T₀ w four A ≐
      coeffAdd three four u (coeffScale three four two (P one)) :=
    (packed_deriv_succ three four r1 T₀ w three A).eqTrans
      ((sum_congr three four hd3
        ((scale_scalar_congr three four _ ((congrMul (.eqRefl three) hA3).eqTrans (Common.mul_one_right three))).eqTrans
          (mod3_scale_zero four _))).eqTrans
        (coeff_add_zero_of_red three four _ p3
          (coeff_scale_one_add three four _ _ p3 hu_red (coeff_scale_one_scale three four two _ p3))))
  have hd5 : Γ ⊢[PRAAx] packedDeriv three four r1 T₀ w (num 5) A ≐
      coeffAdd three four (coeffAdd three four u (coeffScale three four two (P one))) (P three) :=
    (packed_deriv_congr three four r1 T₀ (.eqRefl w)
      (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ four) (.eqRefl A)).eqTrans
      ((packed_deriv_succ three four r1 T₀ w four A).eqTrans
        (sum_congr three four hd4'
          ((scale_scalar_congr three four _ ((congrMul (.eqRefl four) hA4).eqTrans (Common.mul_one_right four))).eqTrans
            ((scalar_right_congr three four four
              (coeff_power_congr three four r1 T₀ (.eqRefl w) (pred_succ three))).eqTrans
              (mod3_scale_four four (P three) (redP three))))))
  have hs := cyclotomic5_sep_digits (Γ := Γ) (n := n)
  have ht0 := (monic_eval_term three four r1 T₀ w cyclotomic5SepSeq zero).eqTrans
    ((scale_scalar_congr three four _ hs.andE₁).eqTrans (coeff_scale_zero three four _ p3))
  have ht1 := (monic_eval_term three four r1 T₀ w cyclotomic5SepSeq one).eqTrans
    ((scale_scalar_congr three four _ hs.andE₂.andE₁).eqTrans (redP one))
  have ht2 := (monic_eval_term three four r1 T₀ w cyclotomic5SepSeq two).eqTrans
    (scale_scalar_congr three four _ hs.andE₂.andE₂.andE₁)
  have ht3 := (monic_eval_term three four r1 T₀ w cyclotomic5SepSeq three).eqTrans
    ((scale_scalar_congr three four _ hs.andE₂.andE₂.andE₂).eqTrans (coeff_scale_zero three four _ p3))
  have hev0 := coeff_sum_zero (Γ := Γ) packedEvalTerm three four (crossData three four r1 T₀ w cyclotomic5SepSeq zero)
  have hev1 : Γ ⊢[PRAAx] packedEval three four r1 T₀ w one cyclotomic5SepSeq ≐ coeffZero three four :=
    (coeff_sum_succ packedEvalTerm three four zero _).eqTrans
      ((sum_congr three four hev0 ht0).eqTrans (empty_add_empty three four))
  have hev2 : Γ ⊢[PRAAx] packedEval three four r1 T₀ w two cyclotomic5SepSeq ≐ P one :=
    (coeff_sum_succ packedEvalTerm three four one _).eqTrans
      ((sum_congr three four hev1 ht1).eqTrans (coeff_zero_add_of_red three four _ p3 (redP one)))
  have hev3 : Γ ⊢[PRAAx] packedEval three four r1 T₀ w three cyclotomic5SepSeq ≐
      coeffAdd three four (P one) (coeffScale three four two (P two)) :=
    (coeff_sum_succ packedEvalTerm three four two _).eqTrans (sum_congr three four hev2 ht2)
  have hev4 : Γ ⊢[PRAAx] packedEval three four r1 T₀ w four cyclotomic5SepSeq ≐
      coeffAdd three four (P one) (coeffScale three four two (P two)) :=
    (coeff_sum_succ packedEvalTerm three four three _).eqTrans
      ((sum_congr three four hev3 ht3).eqTrans
        (coeff_add_zero_of_red three four _ p3
          (coeff_scale_one_add three four _ _ p3 (redP one) (coeff_scale_one_scale three four two _ p3))))
  have hmul_pow (a b : PTm n) : Γ ⊢[PRAAx] coeffMul three four r1 T₀ (P a) (P b) ≐ P (a + b) :=
    (coeff_power_add three four r1 T₀ w a b hp3 h41 hr1).eqSymm
  have hP0_mul (X : PTm n) (hX : Γ ⊢[PRAAx] coeffScale three four one X ≐ X) :
      Γ ⊢[PRAAx] coeffMul three four r1 T₀ u X ≐ X := coeff_unit_mul_of_red three four r1 T₀ X hp3 h41 hr1 hX
  have h12 : Γ ⊢[PRAAx] coeffMul three four r1 T₀ (P one) (coeffAdd three four (P one) (coeffScale three four two (P two))) ≐
      coeffAdd three four (P two) (coeffScale three four two (P three)) :=
    (mul_add_vec three four r1 T₀ _ _ _ p3).eqTrans
      (sum_congr three four
        ((hmul_pow one one).eqTrans (coeff_power_congr three four r1 T₀ (.eqRefl w) (by apply deriveNat; ipra_simps; norm_num)))
        ((coeff_scalar_right three four r1 T₀ two _ _ p3 h41).eqTrans
          (scalar_right_congr three four two
            ((hmul_pow one two).eqTrans (coeff_power_congr three four r1 T₀ (.eqRefl w) (by apply deriveNat; ipra_simps; norm_num))))))
  have h2_term : Γ ⊢[PRAAx] coeffMul three four r1 T₀ (coeffScale three four two (P one))
      (coeffAdd three four (P one) (coeffScale three four two (P two))) ≐
      coeffAdd three four (coeffScale three four two (P two)) (P three) :=
    (coeff_scalar_left three four r1 T₀ two _ _ p3).eqTrans
      ((scalar_right_congr three four two h12).eqTrans
        ((scalar_sum_vec three four two _ _ p3).eqTrans
          (sum_congr three four (.eqRefl _)
            ((scale_mul three four two two _ p3).eqTrans
              ((scale_scalar_congr three four _ (by apply deriveNat; ipra_simps; norm_num :
                Γ ⊢[PRAAx] (two : PTm n) * two ≐ four)).eqTrans
                (mod3_scale_four four (P three) (redP three)))))))
  have h0_term : Γ ⊢[PRAAx] coeffMul three four r1 T₀ u
      (coeffAdd three four (P one) (coeffScale three four two (P two))) ≐
      coeffAdd three four (P one) (coeffScale three four two (P two)) :=
    hP0_mul _ (coeff_scale_one_add three four _ _ p3 (redP one) (coeff_scale_one_scale three four two _ p3))
  have h5_eq_u : Γ ⊢[PRAAx] P (three + two) ≐ u :=
    (coeff_power_congr three four r1 T₀ (.eqRefl w) (by apply deriveNat; ipra_simps; norm_num)).eqTrans
      (cyclotomic5_pow5 N T₀ hN)
  have h3_term : Γ ⊢[PRAAx] coeffMul three four r1 T₀ (P three)
      (coeffAdd three four (P one) (coeffScale three four two (P two))) ≐
      coeffAdd three four (P four) (coeffScale three four two u) :=
    (mul_add_vec three four r1 T₀ _ _ _ p3).eqTrans
      (sum_congr three four
        ((hmul_pow three one).eqTrans (coeff_power_congr three four r1 T₀ (.eqRefl w) (by apply deriveNat; ipra_simps; norm_num)))
        ((coeff_scalar_right three four r1 T₀ two _ _ p3 h41).eqTrans
          (scalar_right_congr three four two ((hmul_pow three two).eqTrans h5_eq_u))))
  have hprod_expand : Γ ⊢[PRAAx]
      coeffMul three four r1 T₀
        (coeffAdd three four (coeffAdd three four u (coeffScale three four two (P one))) (P three))
        (coeffAdd three four (P one) (coeffScale three four two (P two))) ≐
      coeffAdd three four
        (coeffAdd three four (coeffAdd three four (P one) (coeffScale three four two (P two)))
          (coeffAdd three four (coeffScale three four two (P two)) (P three)))
        (coeffAdd three four (P four) (coeffScale three four two u)) :=
    (add_mul_vec three four r1 T₀ _ _ _ p3).eqTrans
      (sum_congr three four ((add_mul_vec three four r1 T₀ _ _ _ p3).eqTrans (sum_congr three four h0_term h2_term))
        h3_term)
  have hregroup : Γ ⊢[PRAAx]
      coeffAdd three four
        (coeffAdd three four (coeffAdd three four (P one) (coeffScale three four two (P two)))
          (coeffAdd three four (coeffScale three four two (P two)) (P three)))
        (coeffAdd three four (P four) (coeffScale three four two u)) ≐
      sum5 four (coeffScale three four two u) (P one) (P two) (P three) (P four) := by
    let s2 := coeffScale three four two (P two)
    have hp123 : Γ ⊢[PRAAx] coeffAdd three four (coeffAdd three four (P one) s2) (coeffAdd three four s2 (P three)) ≐
        coeffAdd three four (P one) (coeffAdd three four (P two) (P three)) :=
      (add_assoc_vec three four (P one) s2 (coeffAdd three four s2 (P three)) p3).eqTrans
        (sum_congr three four (.eqRefl _)
          ((add_assoc_vec three four s2 s2 (P three) p3).eqSymm.eqTrans
            (sum_congr three four (mod3_scale_two_add_two four (P two) (redP two)) (.eqRefl _))))
    have hp4u : Γ ⊢[PRAAx] coeffAdd three four (P four) (coeffScale three four two u) ≐
        coeffAdd three four (coeffScale three four two u) (P four) :=
      add_comm_vec three four _ _
    have hs_step : Γ ⊢[PRAAx]
        coeffAdd three four (coeffAdd three four (P one) (coeffAdd three four (P two) (P three)))
          (coeffAdd three four (coeffScale three four two u) (P four)) ≐
        sum5 four (coeffScale three four two u) (P one) (P two) (P three) (P four) :=
      (add_assoc_vec three four _ (coeffScale three four two u) (P four) p3).eqSymm.eqTrans
        (sum_congr three four
          ((add_comm_vec three four _ (coeffScale three four two u)).eqTrans
            (add_assoc_vec three four (coeffScale three four two u) (P one) _ p3).eqSymm)
          (.eqRefl (P four)))
    exact (sum_congr three four hp123 hp4u).eqTrans hs_step
  have h2u_split : Γ ⊢[PRAAx] coeffScale three four two u ≐ coeffAdd three four u u := by
    have h2 : Γ ⊢[PRAAx] (two : PTm n) ≐ one + one := by apply deriveNat; ipra_simps; norm_num
    have h1 : Γ ⊢[PRAAx] coeffScale three four two u ≐ coeffScale three four (one + one) u := by
      ipra_rw [h2] using [subst_coeffScale]
    exact h1.eqTrans ((scalar_add_vec three four one one u p3).eqTrans (sum_congr three four hu_red hu_red))
  have hsum5_u : Γ ⊢[PRAAx] sum5 four (coeffScale three four two u) (P one) (P two) (P three) (P four) ≐ u := by
    have hadd_split : Γ ⊢[PRAAx] sum5 four (coeffAdd three four u u) (P one) (P two) (P three) (P four) ≐
        coeffAdd three four u (sum5 four u (P one) (P two) (P three) (P four)) := by
      have hz_split : Γ ⊢[PRAAx] coeffAdd three four (sum5 four u (coeffZero three four) (coeffZero three four)
          (coeffZero three four) (coeffZero three four))
          (sum5 four u (P one) (P two) (P three) (P four)) ≐
          sum5 four (coeffAdd three four u u) (P one) (P two) (P three) (P four) :=
        (sum5_add four u _ _ _ _ u _ _ _ _).eqTrans
          (sum5_congr four (.eqRefl _) (coeff_zero_add_of_red three four _ p3 (redP one))
            (coeff_zero_add_of_red three four _ p3 (redP two))
            (coeff_zero_add_of_red three four _ p3 (redP three))
            (coeff_zero_add_of_red three four _ p3 (redP four)))
      have hz0 := empty_add_empty (Γ := Γ) three four
      have hu0 : Γ ⊢[PRAAx] coeffAdd three four u (coeffZero three four) ≐ u :=
        coeff_add_zero_of_red three four u p3 hu_red
      have hu_inner : Γ ⊢[PRAAx] coeffAdd three four (coeffAdd three four u (coeffZero three four))
          (coeffAdd three four (coeffZero three four) (coeffZero three four)) ≐ u :=
        (sum_congr three four hu0 hz0).eqTrans hu0
      have hu_left : Γ ⊢[PRAAx] sum5 four u (coeffZero three four) (coeffZero three four)
          (coeffZero three four) (coeffZero three four) ≐ u :=
        (sum_congr three four hu_inner (.eqRefl _)).eqTrans hu0
      exact hz_split.eqSymm.eqTrans (sum_congr three four hu_left (.eqRefl _))
    have hsum_zero' : Γ ⊢[PRAAx] sum5 four u (P one) (P two) (P three) (P four) ≐ coeffZero three four :=
      (sum5_congr four (coeff_power_zero three four r1 T₀ w).eqSymm (.eqRefl _) (.eqRefl _)
        (.eqRefl _) (.eqRefl _)).eqTrans (cyclotomic5_sum_zero N T₀ hN)
    exact (sum5_congr four h2u_split (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)).eqTrans
      (hadd_split.eqTrans ((sum_congr three four (.eqRefl u) hsum_zero').eqTrans
        (coeff_add_zero_of_red three four u p3 hu_red)))
  have hres_r1 : Γ ⊢[PRAAx] coeffMul three four r1 T₀
      (packedDeriv three four r1 T₀ (basis three four one) (num 5) A)
      (packedEval three four r1 T₀ (basis three four one) four cyclotomic5SepSeq) ≐ u :=
    (mul_pair_congr three four r1 T₀ hd5 hev4).eqTrans
      (hprod_expand.eqTrans (hregroup.eqTrans hsum5_u))
  ipra_rw [hr_eq] using [subst_coeffMul, subst_packedDeriv, subst_packedEval, subst_coeffUnit]
  exact hres_r1

end Cyclotomic5Algebra

end CyclotomicFive

/-! ## Section 3: Unconditional 4-Site Witness & Tower Root Embeddings (`p = 3, H = 5`) -/

section FourSiteUnconditional

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem p3_H5_norm_one :
    Γ ⊢[PRAAx] rem ((num 5 : PTm n) * two * (one * one)) three ≐ one := by
  have heq : Γ ⊢[PRAAx] (num 5 : PTm n) * two * (one * one) ≐ num 10 := by
    apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 remF heq three_eq_num3).eqTrans
    ((rem_numeral 10 3 (by omega)).eqTrans (by apply deriveNat; ipra_simps; norm_num))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem lt_four_of_GI {G I N : PTm n}
    (hI : Γ ⊢[PRAAx] le one I) (hGI : Γ ⊢[PRAAx] I * four ≐ G) (sizeG : Γ ⊢[PRAAx] lt (succ G) N) :
    Γ ⊢[PRAAx] lt four N := by
  have h4G : Γ ⊢[PRAAx] le four G := le_congr (one_mul four) hGI (Common.mul_le_mul hI (le_refl four))
  exact lt_of_le_of_lt h4G (lt_of_le_of_lt (le_succ_self G) sizeG)

/-- Unconditional 4-site first-block asymmetry at `p = 3, H = 5, d = 4` using `Φ₅` over `𝔽₃`. -/
theorem four_site_unconditional_asymmetry_p3_H5
    (G N I T S₀ m E_gaps r i : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * four ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I (pw three m))
    (hi : Γ ⊢[PRAAx] lt i r) (he : Γ ⊢[PRAAx] entry E_gaps i ≐ one) :
    let p := (three : PTm n)
    let H := (num 5 : PTm n)
    let d := (four : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p d one
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I d Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) one
    let e_i := entry E_gaps i
    let T_i := unitAction H (negativePower p H e_i)
    let v := entry T_i zero
    let F_pair := formPairing p G rI T (wordLength d (phi H)) (phi H) M
      (wordVarTable p G rI T d (phi H)) (constantWeights H two) e_i H
    let addr_uv := firstBlockAddress d (phi H) zero v (pw p e_i)
    let addr_vu := firstBlockAddress d (phi H) v zero (pw p e_i)
    Γ ⊢[PRAAx]
      (phi H ≐ d) ⋏
      lt v (phi H) ⋏ neg (zero ≐ v) ⋏
      (entry F_pair addr_uv ≐ coeffUnit p G rI T) ⋏
      (entry F_pair addr_vu ≐ coeffZero p G) ⋏
      neg (entry F_pair addr_uv ≐ entry F_pair addr_vu) := by
  have h4N := lt_four_of_GI hI hGI sizeG
  exact four_site_asymmetry_p3_H5 G N (cyclotomic5Seq N) I four T S₀ m E_gaps r one two
    (basis three four one) i hG hGI hI sizeG le_two_four
    (monic_word_seq_top three four (num 40) N h4N)
    (monic_word_seq_high_dvd three four (num 40) N three)
    hm (cyclotomic5_separated_powers N S₀ h4N) p3_H5_norm_one hi he

/-- Unconditional 4-site scalar impossibility at `p = 3, H = 5, d = 4` using `Φ₅` over `𝔽₃`. -/
theorem four_site_unconditional_not_scalar_p3_H5
    (G N I T S₀ m E_gaps r i F_sc R_sc S_sc M_sc C_sc W_sc m_sc : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * four ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I (pw three m))
    (hi : Γ ⊢[PRAAx] lt i r) (he : Γ ⊢[PRAAx] entry E_gaps i ≐ one)
    (hF_sc : Γ ⊢[PRAAx] le one F_sc) (hR_sc : Γ ⊢[PRAAx] lt R_sc (pw three F_sc))
    (hu_sc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m_sc) ⟶
      entry (entry (Syn.shift M_sc) (var 0)) zero ≐
        coeffScale (Syn.shift three) (Syn.shift F_sc)
          (entry (entry (Syn.shift C_sc) (var 0)) zero)
          (basis (Syn.shift three) (Syn.shift F_sc) zero)))
    (hv_sc :
      let v := entry (unitAction (num 5) (negativePower three (num 5) (entry E_gaps i))) zero
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m_sc) ⟶
        entry (entry (Syn.shift M_sc) (var 0)) (Syn.shift v) ≐
          coeffScale (Syn.shift three) (Syn.shift F_sc)
            (entry (entry (Syn.shift C_sc) (var 0)) (Syn.shift v))
            (basis (Syn.shift three) (Syn.shift F_sc) zero))) :
    let p := (three : PTm n)
    let H := (num 5 : PTm n)
    let d := (four : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p d one
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I d Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) one
    let e_i := entry E_gaps i
    let T_i := unitAction H (negativePower p H e_i)
    let v := entry T_i zero
    let F_pair := formPairing p G rI T (wordLength d (phi H)) (phi H) M
      (wordVarTable p G rI T d (phi H)) (constantWeights H two) e_i H
    let F_sc_pair := formPairing p F_sc R_sc S_sc (wordLength d (phi H)) (phi H) M_sc
      (wordVarTable p F_sc R_sc S_sc d (phi H)) W_sc e_i m_sc
    let addr_uv := firstBlockAddress d (phi H) zero v (pw p e_i)
    let addr_vu := firstBlockAddress d (phi H) v zero (pw p e_i)
    Γ ⊢[PRAAx] neg ((entry F_sc_pair addr_uv ≐ entry F_pair addr_uv) ⋏
      (entry F_sc_pair addr_vu ≐ entry F_pair addr_vu)) := by
  have h4N := lt_four_of_GI hI hGI sizeG
  exact four_site_not_scalar_p3_H5 G N (cyclotomic5Seq N) I four T S₀ m E_gaps r one two
    (basis three four one) i F_sc R_sc S_sc M_sc C_sc W_sc m_sc
    hG hGI hI sizeG le_two_four
    (monic_word_seq_top three four (num 40) N h4N)
    (monic_word_seq_high_dvd three four (num 40) N three)
    hm (cyclotomic5_separated_powers N S₀ h4N) p3_H5_norm_one hi he hF_sc hR_sc hu_sc hv_sc

section TowerRootsP3H5

variable [PackedMonicCoefficients]

/-- Unconditional lifted 5th root of unity in `E = (ℤ/3^k)[w]/(Φ₅)` with `separatedPowers`. -/
theorem four_site_e_root_of_unity_p3_H5 (k N S0 T₀ : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (haN : Γ ⊢[PRAAx] lt four N) :
    let q := pw three k
    let A := cyclotomic5Seq N
    let R0 := generatorRelation q four (residueVector q four A)
    let Z_k := basis three four one
    let w0 := coeffScale q four one Z_k
    let Z_E := nthRootIter q four R0 S0 (coeffUnit q four R0 S0) (num 5) w0 (coeffScale q four two w0) k
    Γ ⊢[PRAAx] coeffScale q four one Z_E ≐ Z_E ⋏
      separatedPowers q four R0 S0 Z_E (num 5) ⋏
      coeffScale three four one Z_E ≐ coeffScale three four one Z_k := by
  intro q A R0 Z_k w0 Z_E
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two
  have h5_1 : Γ ⊢[PRAAx] le one (num 5 : PTm n) :=
    le_trans le_one_four (le_of_eq_add (d := one) (by apply deriveNat; ipra_simps; norm_num))
  have h5inv : Γ ⊢[PRAAx] rem ((num 5 : PTm n) * two) three ≐ one :=
    (congrAp2 remF (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 5 : PTm n) * two ≐ num 10)
      three_eq_num3).eqTrans ((rem_numeral 10 3 (by omega)).eqTrans (by apply deriveNat; ipra_simps; norm_num))
  have sep_k := cyclotomic5_separated_powers N T₀ haN
  have hroot := tower_e_root_of_unity three k N A four S0 T₀ (num 5) two Z_k
    hp3 hk le_two_four (le_of_lt haN) h5_1 h5inv sep_k.andE₁
  have hsep := tower_e_separated_powers three k N A four S0 T₀ (num 5) two Z_k
    hp3 hk le_two_four (le_of_lt haN) h5_1 h5inv sep_k
  exact .andI hroot.andE₁ (.andI hsep hroot.andE₂.andE₂.andE₂)

/-- Unconditional lifted and embedded 5th root of unity in `𝒜' = (ℤ/3^k)[Y]/(Φ₅(Y)^D - 3 U₀)`
with `separatedPowers` and `𝒜̄` residue compatibility for `p = 3, H = 5`. -/
theorem four_site_tower_root_p3_H5
    (k F G N D I E S S0 T T₀ U0 V S₂ t : PTm n)
    (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * four ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * four ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hm : Γ ⊢[PRAAx] le I (pw three (four * t)))
    (inv :
      let A := cyclotomic5Seq N
      let q := pw three k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F three U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S) :
    let A := cyclotomic5Seq N
    let q := pw three k
    let R0 := generatorRelation q four (residueVector q four A)
    let Z_k := basis three four one
    let w0 := coeffScale q four one Z_k
    let Z_E := nthRootIter q four R0 S0 (coeffUnit q four R0 S0) (num 5) w0 (coeffScale q four two w0) k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F three U0))
    let u0 := packedEval q F R S (basis q F one) four cyclotomic5SepSeq
    let W := newtonRoot q F R S (num 5) A (basis q F one) u0 (D * k)
    let Z_𝒜 := packedEval q F R S W four Z_E
    let rI := generatorRelation three G (substitutionVector three G N A I (coeffZero three G))
    let xI := pairT (pairT three F) (packedEvalData three G rI T (basis three G one) F)
    let wI := coeffPower three G rI T (basis three G one) (pw three (four * t))
    Γ ⊢[PRAAx] coeffHom packedEvalBody q four R0 S0 q F R S (packedEvalData q F R S W four) ⋏
      coeffScale q F one Z_𝒜 ≐ Z_𝒜 ⋏
      coeffPower q F R S Z_𝒜 (num 5) ≐ coeffUnit q F R S ⋏
      separatedPowers q F R S Z_𝒜 (num 5) ⋏
      inst2 (composeBody projectBody packedEvalBody) Z_𝒜 xI ≐ packedEval three G rI T wI four Z_k := by
  intro A q R0 Z_k w0 Z_E R u0 W Z_𝒜 rI xI wI
  have h5_1 : Γ ⊢[PRAAx] le one (num 5 : PTm n) :=
    le_trans le_one_four (le_of_eq_add (d := one) (by apply deriveNat; ipra_simps; norm_num))
  have h5inv : Γ ⊢[PRAAx] rem ((num 5 : PTm n) * two) three ≐ one :=
    (congrAp2 remF (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 5 : PTm n) * two ≐ num 10)
      three_eq_num3).eqTrans ((rem_numeral 10 3 (by omega)).eqTrans (by apply deriveNat; ipra_simps; norm_num))
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have haN : Γ ⊢[PRAAx] lt four N := lt_four_of_GI hD hFD size
  have high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift four) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))) := monic_word_seq_high_dvd three four (num 40) N q
  have hraw := tower_root_of_unity_embed three k F G N A D I E four S S0 T T₀ U0 V S₂
    cyclotomic5SepSeq (four * t) (num 5) two Z_k
    prime_three hk hF hFD size hG hGI hI hIE le_two_four haN
    (monic_word_seq_top three four (num 40) N haN) high
    inv (cyclotomic5_separable N T₀ haN) hm (cyclotomic5_frobenius_pow N T₀ t haN)
    h5_1 h5inv (cyclotomic5_separated_powers N T₀ haN)
  exact hraw

end TowerRootsP3H5

end FourSiteUnconditional

#print axioms monic_word_seq_at
#print axioms monic_word_seq_low
#print axioms monic_word_seq_top
#print axioms monic_word_seq_high
#print axioms monic_word_seq_high_dvd
#print axioms monic_word_seq_generator_relation
#print axioms monic_word_seq_generator_relation_one
#print axioms monic_word_seq_e_separated_powers
#print axioms monic_word_seq_root_of_unity_embed
#print axioms cyclotomic5_word_lt
#print axioms cyclotomic5_digit_eq_one
#print axioms cyclotomic5_seq_at
#print axioms cyclotomic5_sep_digits
#print axioms cyclotomic5_rel_eq
#print axioms cyclotomic5_w4_eq
#print axioms cyclotomic5_sum_zero
#print axioms cyclotomic5_pow5
#print axioms cyclotomic5_sep_of_sum_zero
#print axioms cyclotomic5_separated_powers
#print axioms cyclotomic5_frobenius_pow
#print axioms cyclotomic5_separable
#print axioms four_site_unconditional_asymmetry_p3_H5
#print axioms four_site_unconditional_not_scalar_p3_H5
#print axioms four_site_e_root_of_unity_p3_H5
#print axioms four_site_tower_root_p3_H5

end LeanProofs.IPRA.Algebra.FiniteSeries
