import IPRADerivations.Algebra.FiniteSeries.TowerRetractMap
import IPRADerivations.Algebra.FiniteSeries.TowerRamifiedBase
import IPRADerivations.Algebra.FiniteSeries.NegativePowerRoutes

/-! # Cyclotomic Fourier Word Reads and Unit-Adjusted Uniformizer Transport

Connects the constructive negative-power cyclotomic route family (`NegativePowerRoutes`),
the weighted source Fourier contraction (`TowerFourierContract`), the ramified-tower
retraction (`TowerRetractMap`), and normalized word reads (`NormalizedWordRead`) across
unit-adjusted uniformizers `Xtilde = t · X` (`TowerRamifiedBase`), with zero `GRH` imports:

1. **Section 1 (Cyclotomic Fourier Resolution & Weighted Source Lift)**:
   Specializes `tower_residue_fourier_resolution`, `tower_weighted_source_lift`, and
   `tower_weighted_source_lift_scalar` to `Q := phi H`, `K := labels H`,
   `T_maps := forwardTable p H E_gaps r`, `B_maps := inverseTable p H E_gaps r` under
   only `1 ≤ H` and `p ∤ H`.
2. **Section 2 (Normalized Word Read & Base-Retract Targets)**:
   Combines the cyclotomic weighted source lift with `tower_scaled_entry_target` and
   `tower_e_digits_eq_cleared_scalar` (`tower_cyclotomic_normalized_read_target`,
   `tower_cyclotomic_normalized_read_of_retract`).
3. **Section 3 (Unit-Adjusted Uniformizer Transport for Exponentials & Word Reads)**:
   Proves `jet_piece_unit_shift`, `jet_main_term_unit_shift`, `jet_exponential_unit_shift`,
   `tower_unit_adjust_residual_eq`, `tower_unit_adjust_degree_factor`,
   `tower_unit_adjust_normalized_read_entry`, and `tower_unit_adjust_normalized_read`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)

section CyclotomicFourierSource

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cyclotomic specialization of `tower_residue_fourier_resolution` using `labels H`,
`forwardTable p H E_gaps r`, and `inverseTable p H E_gaps r`. -/
theorem tower_cyclotomic_fourier_resolution
    (p G N A I a T S₀ m N_jet H E_gaps Z_gap Λ r d scale w_mult Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let T_maps := forwardTable p H E_gaps r
    Γ ⊢[PRAAx] gapFamily p G rI T N_jet (phi H) M Z_gap E_gaps Λ r d (constantWeights H w_mult) H ≐
      coupledTarget p G rI T N_jet (phi H) Z_gap E_gaps T_maps Λ r d := by
  have inj := distinct_labels H hH
  have perm := partner_permutations p H E_gaps r hH hp nd
  have hlabels := partner_labels p H E_gaps r hH hp nd
  exact tower_residue_fourier_resolution p G N A I a T S₀ m N_jet H (phi H) (labels H)
    (inverseTable p H E_gaps r) (forwardTable p H E_gaps r) E_gaps Z_gap Λ r d scale w_mult Z_k
    hp hG hGI hI sizeG ha hA1 highp hm hH rootk inj norm perm hlabels

variable [PackedMonicCoefficients]

/-- Cyclotomic specialization of `tower_weighted_source_lift` using `labels H`,
`forwardTable p H E_gaps r`, and `inverseTable p H E_gaps r`. -/
theorem tower_cyclotomic_weighted_source_lift
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H) M Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let T_maps := forwardTable p H E_gaps r
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H) Z_gap E_gaps T_maps Λ_res r d_pow) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) H (constantWeights H w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) := by
  have inj := distinct_labels H hH
  have perm := partner_permutations p H E_gaps r hH hp nd
  have hlabels := partner_labels p H E_gaps r hH hp nd
  exact tower_weighted_source_lift f_src p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H
    (phi H) (labels H) (inverseTable p H E_gaps r) (forwardTable p H E_gaps r)
    E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    rootk inj norm_f perm hlabels other res_B

/-- Scalar-unit specialization of `tower_cyclotomic_weighted_source_lift` for `U₀ = u·e₀`
with `u·v ≡ 1 (mod q)`. -/
theorem tower_cyclotomic_weighted_source_lift_scalar
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ u v S₂ d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H) M Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let T_maps := forwardTable p H E_gaps r
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H) Z_gap E_gaps T_maps Λ_res r d_pow) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let V := coeffScale q F v (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) H (constantWeights H w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) := by
  have inj := distinct_labels H hH
  have perm := partner_permutations p H E_gaps r hH hp nd
  have hlabels := partner_labels p H E_gaps r hH hp nd
  exact tower_weighted_source_lift_scalar f_src p k F G N A D I E a S T S₀ u v S₂ d L y_src W_pre B H
    (phi H) (labels H) (inverseTable p H E_gaps r) (forwardTable p H E_gaps r)
    E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k
    hp hk hF hFD size hG hGI hI hIE ha hA1 high huv supp_rows vanish_rows res_rows hm_frob hH
    rootk inj norm_f perm hlabels other res_B

end CyclotomicFourierSource

section NormalizedWordReadAndRetract

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Combine `tower_cyclotomic_weighted_source_lift` at `k := d + d`, `m_exp := quo d two`
with `tower_scaled_entry_target` and `WordRead.normalized_read_of_entry`: when the
unperturbed source jet `Y_src` carries `scaledEntry` at `wordIndex d L j d` against `X`,
the perturbed word read matches `entry (clearedScalar p d F R S y) l` and `q · y` is integral. -/
theorem tower_cyclotomic_normalized_read_target
    (f_src : PTm 2)
    (p F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob Z_k y j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (supp_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H) M Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let T_maps := forwardTable p H E_gaps r
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p (d + d)) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H) Z_gap E_gaps T_maps Λ_res r d_pow)
    (hsc :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) H (constantWeights H w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      Γ ⊢[PRAAx] scaledEntry p (d + d) F R S X d y (entry Y_src (wordIndex d L j d))) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let N_jet := wordLength d L
    let P := weightedSum f_src q F N_jet H (constantWeights H w_mult) y_src
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y_pert := jetMul q F R S N_jet (wordTable d L q F W_pre)
      (jetExponential p (d + d) F R S X d N_jet
        (jetAdd q F N_jet (wordTable d L q F B)
          (jetAct q F R S N_jet (coeffPower q F R S X I) (wordTable d L q F Ew)))
        (quo d two))
    Γ ⊢[PRAAx] wordLow d L q F Ew two ⋏
      integral p (multiply (natCode q) y) ⋏
      (WordRead.normalizedRead p D d L F R S X V Y_pert j l ≐
        entry (clearedScalar p d F R S y) l) := by
  intro q R X N_jet P Ew Y_pert
  let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have sl := tower_cyclotomic_weighted_source_lift f_src p (d + d) F G N A D I E a S T S₀ U0 V
    S₂ d L y_src W_pre B H E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob (quo d two) Z_k
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    nd rootk norm_f other res_B
  have hsc' := tower_scaled_entry_target p F N A D a S U0 V d y (entry Y_src (wordIndex d L j d))
    hp hd hF hD hFD size hA1 high inv hsc
  have hnr := WordRead.normalized_read_of_entry p D d L F R S X V Y_pert Y_src j l
    (clearedScalar p d F R S y) sl.andE₂ hsc'.andE₂
  exact .andI sl.andE₁ (.andI hsc'.andE₁ hnr)

/-- Combine `tower_cyclotomic_weighted_source_lift` at `k := d + d`, `m_exp := quo d two`
with `tower_e_digits_eq_cleared_scalar`: if the unperturbed normalized top-degree vector
`v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))`
has `0`-th `towerEDigits` entry equal to `clearedScalar p d a R0 S0 y` and all positive
`towerEDigits` entries equal to `coeffZero q a`, then the perturbed word read matches
`entry (clearedScalar p d F R S y) l`. -/
theorem tower_cyclotomic_normalized_read_of_retract
    (f_src : PTm 2)
    (p F G N A D I E a S T S₀ U0 V S₂ R0 S0 W C d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob Z_k y j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (supp_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H) M Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let T_maps := forwardTable p H E_gaps r
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p (d + d)) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H) Z_gap E_gaps T_maps Λ_res r d_pow)
    (hG_poly : Γ ⊢[PRAAx] polyMonic (pw p (d + d)) two (weightedRoot (pw p (d + d)) zero zero) S₂ N
      (scalarImage (pw p (d + d)) two N A) a)
    (hW :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      Γ ⊢[PRAAx] W ≐ coeffAdd q F (basis q F one) (coeffMul q F R S X C))
    (hom :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a))
    (hR0 : Γ ⊢[PRAAx] lt R0 (pw (pw p (d + d)) a))
    (hd0 :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) H (constantWeights H w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
      Γ ⊢[PRAAx] entry (towerEDigits q F R S (basis q F one) X C N A D a S₂ U0 p v (d + d)) zero ≐
        clearedScalar p d a R0 S0 y)
    (hdt :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) H (constantWeights H w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ lt zero (var 0) ⟶
        entry (Syn.shift (towerEDigits q F R S (basis q F one) X C N A D a S₂ U0 p v (d + d))) (var 0) ≐
          coeffZero (Syn.shift q) (Syn.shift a))) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let N_jet := wordLength d L
    let P := weightedSum f_src q F N_jet H (constantWeights H w_mult) y_src
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y_pert := jetMul q F R S N_jet (wordTable d L q F W_pre)
      (jetExponential p (d + d) F R S X d N_jet
        (jetAdd q F N_jet (wordTable d L q F B)
          (jetAct q F R S N_jet (coeffPower q F R S X I) (wordTable d L q F Ew)))
        (quo d two))
    Γ ⊢[PRAAx] wordLow d L q F Ew two ⋏
      (WordRead.normalizedRead p D d L F R S X V Y_pert j l ≐
        entry (clearedScalar p d F R S y) l) := by
  intro q R X N_jet P Ew Y_pert
  let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
  let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp (d + d)
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have ha1 := le_trans Common.one_le_two ha
  have haF : Γ ⊢[PRAAx] le a F := le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a))
  have haN : Γ ⊢[PRAAx] lt a N := lt_of_le_of_lt haF (lt_of_le_of_lt (le_succ_self F) size)
  have sl := tower_cyclotomic_weighted_source_lift f_src p (d + d) F G N A D I E a S T S₀ U0 V
    S₂ d L y_src W_pre B H E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob (quo d two) Z_k
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    nd rootk norm_f other res_B
  have spec := tower_packet_spec p (d + d) F N A D a S U0 V h2p hk hF hFD size haN hA1 high inv
  have hred : Γ ⊢[PRAAx] coeffScale q F one v ≐ v := one_product q F R S _ _ posq
  have hv_eq := (tower_e_digits_eq_cleared_scalar p d F N A D a R S R0 S0 S₂ U0
    (basis q F one) X W C v y h2p hd hF hD ha1 hFD size hG_poly (.eqRefl _) (.eqRefl _) (.eqRefl _)
    hW spec.andE₂.andE₂.andE₁ hom hR0 hred hd0 hdt).2 l
  have hnr : Γ ⊢[PRAAx] WordRead.normalizedRead p D d L F R S X V Y_pert j l ≐
      WordRead.normalizedRead p D d L F R S X V Y_src j l :=
    WordRead.normalized_read_congr p D d L F R S X V Y_pert Y_src j l sl.andE₂
  exact .andI sl.andE₁ (hnr.eqTrans hv_eq)

end NormalizedWordReadAndRetract

section UnitAdjustedUniformizerTransport

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Shifting the uniformizer parameter `X` by a unit factor `t` pulls `t ^ ((p + 1) * m)` out
of each `jetPiece`. -/
theorem jet_piece_unit_shift (p k F R S t X d N m A : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    Γ ⊢[PRAAx] jetPiece p k F R S (coeffMul q F R S t X) d N m A ≐
      jetAct q F R S N (coeffPower q F R S t ((p + one) * m)) (jetPiece p k F R S X d N m A) := by
  intro q
  unfold jetPiece
  have posq := le_trans Common.one_le_two hq
  have hpow := coeff_power_product q F R S t X ((p + one) * m) hq hF hR
  have hact := (jet_act_congr q F R S N hpow (.eqRefl A)).eqTrans
    (jet_act_pair q F R S N _ _ A hq hF hR).eqSymm
  exact (jet_scale_congr q F N (.eqRefl _) hact).eqTrans
    (jet_act_scale q F R S N (coeffPower q F R S t ((p + one) * m))
      (LeanProofs.IPRA.Analysis.ExponentialScalar.weight p k d m)
      (jetAct q F R S N (coeffPower q F R S X ((p + one) * m)) A) posq hF).eqSymm

/-- Shifting `X ↦ t · X` in `jetMainTerm` moves the unit factor `t ^ (p + 1)` onto the input series `A`. -/
theorem jet_main_term_unit_shift (p k F R S t X d N A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    Γ ⊢[PRAAx] jetMainTerm p k F R S (coeffMul q F R S t X) d N A i ≐
      jetMainTerm p k F R S X d N (jetAct q F R S N (coeffPower q F R S t (p + one)) A) i := by
  intro q
  unfold jetMainTerm
  have posq := le_trans Common.one_le_two hq
  have hL := jet_piece_unit_shift p k F R S t X d N i (jetPower q F R S N A i) hq hF hR
  have hA := (jet_act_power q F R S N (coeffPower q F R S t (p + one)) A i hq hF hR).eqTrans
    (jet_act_congr q F R S N (coeff_power_mul q F R S t (p + one) i hq hF hR).eqSymm (.eqRefl _))
  unfold jetPiece
  let cX := coeffPower q F R S X ((p + one) * i)
  let cT := coeffPower q F R S t ((p + one) * i)
  let P := jetPower q F R S N A i
  have hinner :
      Γ ⊢[PRAAx] jetAct q F R S N cX (jetPower q F R S N
          (jetAct q F R S N (coeffPower q F R S t (p + one)) A) i) ≐
        jetAct q F R S N cT (jetAct q F R S N cX P) :=
    (jet_act_congr q F R S N (.eqRefl cX) hA).eqTrans
      ((jet_act_pair q F R S N cX cT P hq hF hR).eqTrans
        ((jet_act_congr q F R S N (coeff_mul_comm q F R S cX cT posq hF) (.eqRefl P)).eqTrans
          (jet_act_pair q F R S N cT cX P hq hF hR).eqSymm))
  have hR' := (jet_scale_congr q F N (.eqRefl _) hinner).eqTrans
    (jet_act_scale q F R S N cT (LeanProofs.IPRA.Analysis.ExponentialScalar.weight p k d i)
      (jetAct q F R S N cX P) posq hF).eqSymm
  exact hL.eqTrans hR'.eqSymm

/-- Shifting `X ↦ t · X` in `jetExponential` equals evaluating at `jetAct (t ^ (p + 1)) A`. -/
theorem jet_exponential_unit_shift (p k F R S t X d N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    Γ ⊢[PRAAx] jetExponential p k F R S (coeffMul q F R S t X) d N A m ≐
      jetExponential p k F R S X d N (jetAct q F R S N (coeffPower q F R S t (p + one)) A) m := by
  intro q
  dsimp only [q]
  unfold jetExponential
  refine jet_sum_congr jetMainBody jetMainBody (pw p k) F N (succ m)
    (jetMainData p k F R S (coeffMul (pw p k) F R S t X) d N A)
    (jetMainData p k F R S X d N (jetAct (pw p k) F R S N (coeffPower (pw p k) F R S t (p + one)) A)) ?_
  ipra_enter [_hi] with [hq, hF, hR] using [subst_jetMainData, subst_jetAct, subst_coeffPower, subst_coeffMul, pw]
  ipra_scope i sh Δ shifting [p, k, F, R, S, t, X, d, N, A]
  refine (jet_main_at p' k' F' R' S' (coeffMul (pw p' k') F' R' S' t' X') d' N' A' i).eqTrans ?_
  refine (jet_main_term_unit_shift p' k' F' R' S' t' X' d' N' A' i hq hF hR).eqTrans ?_
  exact (jet_main_at p' k' F' R' S' X' d' N'
    (jetAct (pw p' k') F' R' S' N' (coeffPower (pw p' k') F' R' S' t' (p' + one)) A') i).eqSymm

/-- Residual action transfer between `X` and `Xtilde` when `tInv · Xtilde = X`. -/
theorem tower_unit_adjust_residual_eq (q F R S N tInv Xtilde X I A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hx : Γ ⊢[PRAAx] coeffMul q F R S tInv Xtilde ≐ X) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffPower q F R S X I) A ≐
      jetAct q F R S N (coeffPower q F R S Xtilde I)
        (jetAct q F R S N (coeffPower q F R S tInv I) A) := by
  have posq := le_trans Common.one_le_two hq
  have hp := (coeff_power_congr q F R S hx.eqSymm (.eqRefl I)).eqTrans
    ((coeff_power_product q F R S tInv Xtilde I hq hF hR).eqTrans
      (coeff_mul_comm q F R S _ _ posq hF))
  exact (jet_act_congr q F R S N hp (.eqRefl A)).eqTrans
    (jet_act_pair q F R S N _ _ A hq hF hR).eqSymm

/-- Exact comparison of `degreeFactor` across uniformizer adjustment `Xtilde = t · X`,
`t^D = U1 · V0` with unit pairs `(U1, V1)` and `(t, tInv)`. -/
theorem tower_unit_adjust_degree_factor (q F R S t tInv V0 U1 V1 X D d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (ht_inv : Γ ⊢[PRAAx] coeffMul q F R S t tInv ≐ coeffUnit q F R S)
    (hUV1 : Γ ⊢[PRAAx] coeffMul q F R S U1 V1 ≐ coeffUnit q F R S)
    (htD : Γ ⊢[PRAAx] coeffPower q F R S t D ≐ coeffMul q F R S U1 V0) :
    Γ ⊢[PRAAx]
      coeffMul q F R S (coeffPower q F R S t d)
        (degreeFactor q F R S (coeffMul q F R S t X) V1 D d) ≐
          degreeFactor q F R S X V0 D d ⋏
      degreeFactor q F R S (coeffMul q F R S t X) V1 D d ≐
        coeffMul q F R S (coeffPower q F R S tInv d) (degreeFactor q F R S X V0 D d) := by
  have posq := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  let P := coeffPower q F R S
  let u := coeffUnit q F R S
  let md := monus D one * d
  have hD_add : Γ ⊢[PRAAx] d + md ≐ D * d :=
    (by ipra_ring : Γ ⊢[PRAAx] d + monus D one * d ≐ (one + monus D one) * d).eqTrans
      (congrMul (eq_add_of_le hD).eqSymm (.eqRefl d))
  have ht_block : Γ ⊢[PRAAx] mul (P t d) (P t md) ≐ mul (P U1 d) (P V0 d) :=
    (coeff_power_add q F R S t d md hq hF hR).eqSymm.eqTrans
      ((coeff_power_congr q F R S (.eqRefl t) hD_add).eqTrans
        ((coeff_power_mul q F R S t D d hq hF hR).eqTrans
          ((coeff_power_congr q F R S htD (.eqRefl d)).eqTrans
            (coeff_power_product q F R S U1 V0 d hq hF hR))))
  have hstep1 : Γ ⊢[PRAAx]
      mul (P t d) (degreeFactor q F R S (mul t X) V1 D d) ≐
      mul (mul (P t d) (P t md)) (mul (P X md) (P V1 d)) := by
    unfold degreeFactor
    refine (mul_pair_congr q F R S (.eqRefl _)
      (mul_pair_congr q F R S (coeff_power_product q F R S t X md hq hF hR) (.eqRefl _))).eqTrans ?_
    refine (coeff_mul_assoc q F R S (P t d) (mul (P t md) (P X md)) (P V1 d) hq hF hR).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S (coeff_mul_assoc q F R S (P t d) (P t md) (P X md) hq hF hR).eqSymm (.eqRefl _)).eqTrans ?_
    exact coeff_mul_assoc q F R S (mul (P t d) (P t md)) (P X md) (P V1 d) hq hF hR
  have hstep2 : Γ ⊢[PRAAx]
      mul (mul (P U1 d) (P V0 d)) (mul (P X md) (P V1 d)) ≐ degreeFactor q F R S X V0 D d := by
    have hcomm := mul_pair_congr q F R S (coeff_mul_comm q F R S (P U1 d) (P V0 d) posq hF)
      (.eqRefl (mul (P X md) (P V1 d)))
    have hinter := coeff_mul_interchange q F R S (P V0 d) (P U1 d) (P X md) (P V1 d) hq hF hR
    have hpair : Γ ⊢[PRAAx] mul (mul (P V0 d) (P X md)) (mul (P U1 d) (P V1 d)) ≐
        mul (degreeFactor q F R S X V0 D d) u :=
      mul_pair_congr q F R S (coeff_mul_comm q F R S (P V0 d) (P X md) posq hF)
        (unit_pair_power q F R S U1 V1 d hq hF hR hUV1)
    have hunit : Γ ⊢[PRAAx] mul (degreeFactor q F R S X V0 D d) u ≐
        degreeFactor q F R S X V0 D d := by
      unfold degreeFactor
      exact (coeff_mul_comm q F R S _ u posq hF).eqTrans
        ((coeff_mul_assoc q F R S u (P X md) (P V0 d) hq hF hR).eqSymm.eqTrans
          (mul_pair_congr q F R S (coeff_power_unit q F R S X md hq hF hR) (.eqRefl _)))
    exact hcomm.eqTrans (hinter.eqTrans (hpair.eqTrans hunit))
  have ha : Γ ⊢[PRAAx] mul (P t d) (degreeFactor q F R S (mul t X) V1 D d) ≐
      degreeFactor q F R S X V0 D d :=
    hstep1.eqTrans ((mul_pair_congr q F R S ht_block (.eqRefl _)).eqTrans hstep2)
  have ht_pair_inv : Γ ⊢[PRAAx] mul (P tInv d) (P t d) ≐ u :=
    (coeff_mul_comm q F R S (P tInv d) (P t d) posq hF).eqTrans
      (unit_pair_power q F R S t tInv d hq hF hR ht_inv)
  have hu_df : Γ ⊢[PRAAx] mul u (degreeFactor q F R S (mul t X) V1 D d) ≐
      degreeFactor q F R S (mul t X) V1 D d := by
    unfold degreeFactor
    exact (coeff_mul_assoc q F R S u (P (mul t X) md) (P V1 d) hq hF hR).eqSymm.eqTrans
      (mul_pair_congr q F R S (coeff_power_unit q F R S (mul t X) md hq hF hR) (.eqRefl _))
  have hb : Γ ⊢[PRAAx] degreeFactor q F R S (mul t X) V1 D d ≐
      mul (P tInv d) (degreeFactor q F R S X V0 D d) :=
    hu_df.eqSymm.eqTrans
      ((mul_pair_congr q F R S ht_pair_inv.eqSymm (.eqRefl _)).eqTrans
        ((coeff_mul_assoc q F R S (P tInv d) (P t d) _ hq hF hR).eqTrans
          (mul_pair_congr q F R S (.eqRefl _) ha)))
  exact .andI ha hb

/-- Transport `WordRead.normalizedRead` across uniformizer adjustment `Xtilde = t · X`
for any adjusted series `Y_tilde` satisfying `entry Y_tilde (wordIndex d L j d) = t^d · entry Y (wordIndex d L j d)`. -/
theorem tower_unit_adjust_normalized_read_entry
    (p D d L F R S t tInv V0 U1 V1 X Y Y_tilde j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F)) (hD : Γ ⊢[PRAAx] le one D)
    (ht_inv : Γ ⊢[PRAAx] coeffMul (pw p (d + d)) F R S t tInv ≐ coeffUnit (pw p (d + d)) F R S)
    (hUV1 : Γ ⊢[PRAAx] coeffMul (pw p (d + d)) F R S U1 V1 ≐ coeffUnit (pw p (d + d)) F R S)
    (htD : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S t D ≐ coeffMul (pw p (d + d)) F R S U1 V0)
    (hY : Γ ⊢[PRAAx] entry Y_tilde (wordIndex d L j d) ≐
      coeffMul (pw p (d + d)) F R S (coeffPower (pw p (d + d)) F R S t d) (entry Y (wordIndex d L j d))) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R S (coeffMul q F R S t X) V1 Y_tilde j l ≐
        WordRead.normalizedRead p D d L F R S X V0 Y j l := by
  intro q
  have posq := le_trans Common.one_le_two hq
  have hdf := (tower_unit_adjust_degree_factor q F R S t tInv V0 U1 V1 X D d
    hq hF hR hD ht_inv hUV1 htD).andE₁
  unfold WordRead.normalizedRead
  refine entry_congr ?_ (.eqRefl l)
  refine (mul_pair_congr q F R S (.eqRefl _) hY).eqTrans ?_
  refine (coeff_mul_assoc q F R S _ (coeffPower q F R S t d) _ hq hF hR).eqSymm.eqTrans ?_
  exact mul_pair_congr q F R S ((coeff_mul_comm q F R S _ _ posq hF).eqTrans hdf) (.eqRefl _)

/-- Specializes `tower_unit_adjust_normalized_read_entry` to
`Y_tilde = jetAct q F R S (wordLength d L) (coeffPower q F R S t d) Y`. -/
theorem tower_unit_adjust_normalized_read
    (p D d L F R S t tInv V0 U1 V1 X Y j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d + d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F)) (hD : Γ ⊢[PRAAx] le one D)
    (ht_inv : Γ ⊢[PRAAx] coeffMul (pw p (d + d)) F R S t tInv ≐ coeffUnit (pw p (d + d)) F R S)
    (hUV1 : Γ ⊢[PRAAx] coeffMul (pw p (d + d)) F R S U1 V1 ≐ coeffUnit (pw p (d + d)) F R S)
    (htD : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S t D ≐ coeffMul (pw p (d + d)) F R S U1 V0)
    (hlt : Γ ⊢[PRAAx] lt (wordIndex d L j d) (wordLength d L)) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R S (coeffMul q F R S t X) V1
        (jetAct q F R S (wordLength d L) (coeffPower q F R S t d) Y) j l ≐
        WordRead.normalizedRead p D d L F R S X V0 Y j l :=
  tower_unit_adjust_normalized_read_entry p D d L F R S t tInv V0 U1 V1 X Y
    (jetAct (pw p (d + d)) F R S (wordLength d L) (coeffPower (pw p (d + d)) F R S t d) Y) j l
    hq hF hR hD ht_inv hUV1 htD (jet_act_at _ _ _ _ _ _ _ _ hlt)

end UnitAdjustedUniformizerTransport

#print axioms tower_cyclotomic_fourier_resolution
#print axioms tower_cyclotomic_weighted_source_lift
#print axioms tower_cyclotomic_weighted_source_lift_scalar
#print axioms tower_cyclotomic_normalized_read_target
#print axioms tower_cyclotomic_normalized_read_of_retract
#print axioms jet_piece_unit_shift
#print axioms jet_main_term_unit_shift
#print axioms jet_exponential_unit_shift
#print axioms tower_unit_adjust_residual_eq
#print axioms tower_unit_adjust_degree_factor
#print axioms tower_unit_adjust_normalized_read_entry
#print axioms tower_unit_adjust_normalized_read

end LeanProofs.IPRA.Algebra.FiniteSeries
