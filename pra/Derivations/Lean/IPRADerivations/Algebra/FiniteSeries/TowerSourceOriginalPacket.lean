import IPRADerivations.Algebra.FiniteSeries.TowerSourcePacket
import IPRADerivations.Algebra.FiniteSeries.TowerMonicReadTransport
import IPRADerivations.Algebra.FiniteSeries.TowerFourSiteAllWords

/-! # Specialized Tower Source Original-Packet Bridges and Four-Site Routing Certificate

Specializes `tower_source_packet`, `tower_source_packet_residue`, and `monic_presentation_iso`
to the double-precision (`k = d + d`, `t = d + d`, `m = quo d two`) original-packet layout using
`perturbedWordSource` and `WordRead.normalizedRead`, together with concrete `p = 3, H = 5`
four-site witnesses across all 35 degree-4 words and exact `3`-adic valuation separation (`3^7 ∥ 4374`
on routed words `{8, 76, 140, 400}`, `0` on the remaining 31 words), with zero `GRH` imports and
zero rational canonical-equality axioms:

- `split_gap_nat`, `split_gap_add`
- `tower_source_original_packet`, `tower_source_original_packet_residue`
- `tower_source_monic_iso_original_packet`
- `four_site_tower_original_packet_p3_H5`
- `four_site_monic_iso_all35_original_packet_p3_H5`
- `four_site_routed_valuation_exact_p3_H5`
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply select subst_select select_zero select_one)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scalarResidue)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem num_lt_of_lt (a b : ℕ) (h : a < b) :
    Γ ⊢[PRAAx] lt (num a : PTm n) (num b) :=
  OrderTactics.num_le_num (a := a + 1) (b := b) h

private theorem subst_towerResidualJet {m : ℕ} (σ : Fin n → PTm m) [Coefficients]
    (p q F R S S₂ N A a I E G V M P Q b : PTm n) :
    Syn.subst σ (towerResidualJet p q F R S S₂ N A a I E G V M P Q b) =
      towerResidualJet (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R)
        (Syn.subst σ S) (Syn.subst σ S₂) (Syn.subst σ N) (Syn.subst σ A) (Syn.subst σ a)
        (Syn.subst σ I) (Syn.subst σ E) (Syn.subst σ G) (Syn.subst σ V) (Syn.subst σ M)
        (Syn.subst σ P) (Syn.subst σ Q) (Syn.subst σ b) := by
  simp [towerResidualJet, subst_cutBelow, subst_towerCofactorJet]

private theorem subst_towerWordResidual {m : ℕ} (σ : Fin n → PTm m) [Coefficients]
    (p q F R S S₂ N A a I E G V d L P Q : PTm n) :
    Syn.subst σ (towerWordResidual p q F R S S₂ N A a I E G V d L P Q) =
      towerWordResidual (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R)
        (Syn.subst σ S) (Syn.subst σ S₂) (Syn.subst σ N) (Syn.subst σ A) (Syn.subst σ a)
        (Syn.subst σ I) (Syn.subst σ E) (Syn.subst σ G) (Syn.subst σ V) (Syn.subst σ d)
        (Syn.subst σ L) (Syn.subst σ P) (Syn.subst σ Q) := by
  simp [towerWordResidual, subst_wordProjection, subst_towerResidualJet, subst_wordLength,
    subst_wordBlock]

section SplitGap

/-- Double-precision exponent bounds from a positive degree `d`: `1 ≤ d + d` and `2 ≤ d → 1 ≤ ⌊d / 2⌋`. -/
theorem split_gap_nat (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (d + d) ⋏ (le two d ⟶ le one (quo d two)) := by
  refine .andI (le_trans hd (le_add_right d d)) (.impI ?_)
  let Γ' : List (Fm PTm n) := le two d :: Γ
  have dm : Γ' ⊢[PRAAx] (d ≐ two * quo d two + rem d two) ⋏ lt (rem d two) two :=
    div_mod_at (x := d) (Γ := Γ') (Common.succ_pos one)
  have hd2 : Γ' ⊢[PRAAx] le two d := Prf.hyp0
  ipra_cases (zero_or_succ (quo d two)) as [hz, hs] with [dm, hd2]
  · have hmul : _ ⊢[PRAAx] two * quo d two ≐ zero :=
      (congrMul (.eqRefl two) hz).eqTrans (mul_zero two)
    have hrem_eq : _ ⊢[PRAAx] d ≐ rem d two :=
      dm.andE₁.eqTrans ((congrAdd hmul (.eqRefl (rem d two))).eqTrans (zero_add (rem d two)))
    have hlt2 : _ ⊢[PRAAx] lt d two := lt_congr hrem_eq.eqSymm (.eqRefl two) dm.andE₂
    exact .botE _ (le_lt_absurd _ hd2 hlt2)
  · exact le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ (pred (quo d two)))

/-- Double-precision modulus bounds `1 ≤ p^(d+d)`, `2 ≤ p^(d+d)`, and `p ∣ p^(d+d)`. -/
theorem split_gap_add (p d : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (pw p (d + d)) ⋏ le two (pw p (d + d)) ⋏ dvd p (pw p (d + d)) := by
  have hk : Γ ⊢[PRAAx] le one (d + d) := (split_gap_nat d hd).andE₁
  have posp := le_trans Common.one_le_two hp
  have h1 : Γ ⊢[PRAAx] le one (pw p (d + d)) := pw_one_le posp (d + d)
  have h2 : Γ ⊢[PRAAx] le two (pw p (d + d)) :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have h3 : Γ ⊢[PRAAx] dvd p (pw p (d + d)) :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  exact .andI h1 (.andI h2 h3)

end SplitGap

section GenericOriginalPacket

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients]

/-- Specialize `tower_source_packet` to `k = d + d`, `t = d + d`, `m = quo d two` in terms of
`perturbedWordSource` and `extendedSource`, together with `WordRead.normalizedRead` agreement. -/
theorem tower_source_original_packet
    (p d L F G N A D I E a S T U0 V S₂ P B W j l : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p (d + d)) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul (pw p (d + d)) F
      (generatorRelation (pw p (d + d)) F
        (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0))) S U0 V ≐
      coeffUnit (pw p (d + d)) F
        (generatorRelation (pw p (d + d)) F
          (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0))) S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d + d)) F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d + d)) F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx]
      jetAdd (pw p (d + d)) F (wordLength d L) (jetZero (pw p (d + d)) F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
      jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
        (wordTable d L (pw p (d + d)) F B)) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y := perturbedWordSource p d L F R S X I W B Ew
    let Y₀ := extendedSource p d L F R S X (wordTable d L q F W) P
    Γ ⊢[PRAAx]
      le one F ⋏ lt R (pw q F) ⋏
      (coeffPower q F R S X D ≐ coeffScale q F p U0) ⋏
      (coeffMul q F R S U0 V ≐ coeffUnit q F R S) ⋏
      wordLow d L q F Ew two ⋏
      (Y ≐ Y₀) ⋏
      (WordRead.normalizedRead p D d L F R S X V Y j l ≐
        WordRead.normalizedRead p D d L F R S X V Y₀ j l) := by
  intro q R X Ew Y Y₀
  have hk : Γ ⊢[PRAAx] le one (d + d) := (split_gap_nat d hd1).andE₁
  have pkt := tower_source_packet p (d + d) F G N A D I E a S T U0 V S₂ d L P B W
    (d + d) (quo d two) hp hk hF hFD size hG hGI hIE haN lead high inv supp low norm other same
  have hY : Γ ⊢[PRAAx] Y ≐ Y₀ := pkt.andE₂.andE₂.andE₂.andE₂.andE₂
  have hread := WordRead.normalized_read_congr p D d L F R S X V Y Y₀ j l hY
  exact .andI pkt.andE₁ (.andI pkt.andE₂.andE₁ (.andI pkt.andE₂.andE₂.andE₁
    (.andI pkt.andE₂.andE₂.andE₂.andE₁
      (.andI pkt.andE₂.andE₂.andE₂.andE₂.andE₁ (.andI hY hread)))))

/-- Residue-field inverse variant of `tower_source_original_packet` with `V = towerParameterInverse`. -/
theorem tower_source_original_packet_residue
    (p d L F G N A D I E E₁ a S T T₁ U0 w0 S₂ P B W j l : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hE₁ : Γ ⊢[PRAAx] one + E₁ ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p (d + d)) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T₁ (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T₁ (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T₁)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d + d)) F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d + d)) F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx]
      jetAdd (pw p (d + d)) F (wordLength d L) (jetZero (pw p (d + d)) F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
      jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
        (wordTable d L (pw p (d + d)) F B)) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let V := towerParameterInverse p (d + d) F N A D E₁ a S S₂ U0 w0
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y := perturbedWordSource p d L F R S X I W B Ew
    let Y₀ := extendedSource p d L F R S X (wordTable d L q F W) P
    Γ ⊢[PRAAx]
      le one F ⋏ lt R (pw q F) ⋏
      (coeffPower q F R S X D ≐ coeffScale q F p U0) ⋏
      (coeffMul q F R S U0 V ≐ coeffUnit q F R S) ⋏
      wordLow d L q F Ew two ⋏
      (Y ≐ Y₀) ⋏
      (WordRead.normalizedRead p D d L F R S X V Y j l ≐
        WordRead.normalizedRead p D d L F R S X V Y₀ j l) := by
  intro q R X V Ew Y Y₀
  have hk : Γ ⊢[PRAAx] le one (d + d) := (split_gap_nat d hd1).andE₁
  have pkt := tower_source_packet_residue p (d + d) F G N A D I E E₁ a S T T₁ U0 w0 S₂ d L P B W
    (d + d) (quo d two) hp hk hF hFD size hG hGI hIE ha hE₁ haN lead high resid supp low norm other same
  have hY : Γ ⊢[PRAAx] Y ≐ Y₀ := pkt.andE₂.andE₂.andE₂.andE₂.andE₂
  have hread := WordRead.normalized_read_congr p D d L F R S X V Y Y₀ j l hY
  exact .andI pkt.andE₁ (.andI pkt.andE₂.andE₁ (.andI pkt.andE₂.andE₂.andE₁
    (.andI pkt.andE₂.andE₂.andE₂.andE₁
      (.andI pkt.andE₂.andE₂.andE₂.andE₂.andE₁ (.andI hY hread)))))

/-- Transport a complete tower source original packet across any isomorphic monic presentation
`(q, F, R_alt, S_alt) ↔ (q, F, R, S)` together with cleared normalized word read equality. -/
theorem tower_source_monic_iso_original_packet (Ψ₀ : PTm 2)
    (p D d L F G N A I E a S T U0 V S₂ P B W R_alt S_alt X_to z₀ j l y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p (d + d)) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul (pw p (d + d)) F
      (generatorRelation (pw p (d + d)) F
        (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0))) S U0 V ≐
      coeffUnit (pw p (d + d)) F
        (generatorRelation (pw p (d + d)) F
          (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0))) S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d + d)) F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d + d)) F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx]
      jetAdd (pw p (d + d)) F (wordLength d L) (jetZero (pw p (d + d)) F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
      jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
        (wordTable d L (pw p (d + d)) F B))
    (hR_alt : Γ ⊢[PRAAx] lt R_alt (pw (pw p (d + d)) F))
    (root_iso :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx]
        packedEval q F R S X_to F (coeffPower q F R_alt S_alt (basis q F one) F) ≐
          coeffPower q F R S X_to F)
    (hright :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F R S X_to z₀)
    (hleft :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] modPLeftInv Ψ₀ p q F R S X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀)
    (w : Γ ⊢[PRAAx] word d L j d)
    (hall :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let Y₀ := extendedSource p d L F R S X (wordTable d L q F W) P
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
        WordRead.normalizedRead (Syn.shift p) (Syn.shift D) (Syn.shift d) (Syn.shift L)
          (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (Syn.shift V)
          (Syn.shift Y₀) (Syn.shift j) (var 0) ≐
        entry (clearedScalar (Syn.shift p) (Syn.shift d) (Syn.shift F)
          (Syn.shift R) (Syn.shift S) (Syn.shift y)) (var 0))) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y₀ := extendedSource p d L F R S X (wordTable d L q F W) P
    let bwdData := padicLiftParam p q F R S X_to z₀ (d + d)
    let X_alt := inst2 (padicLiftBody Ψ₀) X bwdData
    let U_alt := inst2 (padicLiftBody Ψ₀) U0 bwdData
    let V_alt := inst2 (padicLiftBody Ψ₀) V bwdData
    let W_alt := jetMap (padicLiftBody Ψ₀) (wordBlock d L) bwdData W
    let B_alt := jetMap (padicLiftBody Ψ₀) (wordBlock d L) bwdData B
    let Ew_alt := jetMap (padicLiftBody Ψ₀) (wordBlock d L) bwdData Ew
    let Y_alt := perturbedWordSource p d L F R_alt S_alt X_alt I W_alt B_alt Ew_alt
    Γ ⊢[PRAAx]
      le one F ⋏ lt R_alt (pw q F) ⋏
      (coeffPower q F R_alt S_alt X_alt D ≐ coeffScale q F p U_alt) ⋏
      (coeffMul q F R_alt S_alt U_alt V_alt ≐ coeffUnit q F R_alt S_alt) ⋏
      wordLow d L q F Ew_alt two ⋏
      (Y_alt ≐ jetMap (padicLiftBody Ψ₀) (wordLength d L) bwdData Y₀) ⋏
      (WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j l ≐
        entry (clearedScalar p d F R_alt S_alt y) l) ⋏
      (WordRead.normalizedRead p D d L F R_alt S_alt X_alt V_alt Y_alt j zero ≐
        rem (scalarResidue p (d + d) (multiply (natCode q) y)) q) := by
  intro q R X Ew Y₀ bwdData X_alt U_alt V_alt W_alt B_alt Ew_alt Y_alt
  letI : UnitalCoefficients :=
    ⟨fun q₀ F₀ R₀ S₀ A₀ hq₀ hF₀ hR₀ => MonicCoefficients.monic_unit_action q₀ F₀ R₀ S₀ A₀ hq₀ hF₀ hR₀⟩
  have ht := tower_source_original_packet p d L F G N A D I E a S T U0 V S₂ P B W j l
    hp hd1 hF hFD size hG hGI hIE haN lead high inv supp low norm other same
  have hF1 := ht.andE₁
  have hR := ht.andE₂.andE₁
  have hroot := ht.andE₂.andE₂.andE₁
  have hinv := ht.andE₂.andE₂.andE₂.andE₁
  have hEw := ht.andE₂.andE₂.andE₂.andE₂.andE₁
  have hYeq := ht.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hs := split_gap_add p d hp hd1
  have hpos := hs.andE₁
  have hq := hs.andE₂.andE₁
  have hd_dvd := hs.andE₂.andE₂
  have hk : Γ ⊢[PRAAx] le one (d + d) := (split_gap_nat d hd1).andE₁
  have posq := pw_one_le (le_trans Common.one_le_two hp) (d + d)
  have hdvd : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hiso := monic_presentation_iso Ψ₀ p q F R_alt S_alt R S X_to z₀ (d + d)
    hp hk hq hd_dvd hdvd hdvd hF hR_alt hR root_iso hright hleft hzero
  have hbwd := hiso.andE₂.andE₁
  have hpow_alt : Γ ⊢[PRAAx] coeffPower q F R_alt S_alt X_alt D ≐ coeffScale q F p U_alt :=
    (coeff_map_power (padicLiftBody Ψ₀) q F R S q F R_alt S_alt bwdData X D hbwd).eqSymm.eqTrans
      ((congrInst2 (padicLiftBody Ψ₀) hroot (.eqRefl bwdData)).eqTrans
        (coeff_map_scale_of_hom (padicLiftBody Ψ₀) q F R S q F R_alt S_alt bwdData p U0
          hq hF1 hR hq hF1 hR_alt hbwd))
  have hinv_alt : Γ ⊢[PRAAx] coeffMul q F R_alt S_alt U_alt V_alt ≐ coeffUnit q F R_alt S_alt :=
    (coeff_map_mul (padicLiftBody Ψ₀) q F R S q F R_alt S_alt bwdData U0 V hbwd).eqSymm.eqTrans
      ((congrInst2 (padicLiftBody Ψ₀) hinv (.eqRefl bwdData)).eqTrans hbwd.andE₂.andE₁)
  have hEw_alt := coeff_map_word_low (padicLiftBody Ψ₀) q F R S q F R_alt S_alt bwdData d L Ew two hbwd hEw
  have hmap_src := coeff_map_perturbed_word_source (padicLiftBody Ψ₀) p d L F R S F R_alt S_alt
    bwdData X I W B Ew hpos hbwd
  have hY_alt : Γ ⊢[PRAAx] Y_alt ≐ jetMap (padicLiftBody Ψ₀) (wordLength d L) bwdData Y₀ :=
    hmap_src.eqSymm.eqTrans (jet_map_congr (padicLiftBody Ψ₀) _ _ hYeq)
  have hread := monic_presentation_iso_normalized_read Ψ₀ p D d L F R_alt S_alt R S X_to z₀
    X V Y₀ X_alt V_alt Y_alt j l y hp hd1 hF hR_alt hR root_iso hright hleft hzero w
    (.eqRefl X_alt) (.eqRefl V_alt) hY_alt.eqSymm hall
  exact .andI hF1 (.andI hR_alt (.andI hpow_alt (.andI hinv_alt (.andI hEw_alt (.andI hY_alt
    (.andI hread.andE₂.andE₁ hread.andE₂.andE₂.andE₁))))))

end GenericOriginalPacket

section FourSiteConcrete

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem four_site_q_congr (q₁ q₂ N S S₂ A U0 V P B : PTm n)
    (hq : Γ ⊢[PRAAx] q₁ ≐ q₂) :
    let R₁ := generatorRelation q₁ (num 32)
      (substitutionVector q₁ (num 32) N A (num 8) (coeffScale q₁ (num 32) three U0))
    let R₂ := generatorRelation q₂ (num 32)
      (substitutionVector q₂ (num 32) N A (num 8) (coeffScale q₂ (num 32) three U0))
    let X₁ := packedEval q₁ (num 32) R₁ S (basis q₁ (num 32) one) (succ four) A
    let X₂ := packedEval q₂ (num 32) R₂ S (basis q₂ (num 32) one) (succ four) A
    let Ew₁ := towerWordResidual three q₁ (num 32) R₁ S S₂ N A four four four (num 16) V
      four four P (wordTable four four q₁ (num 32) B)
    let Ew₂ := towerWordResidual three q₂ (num 32) R₂ S S₂ N A four four four (num 16) V
      four four P (wordTable four four q₂ (num 32) B)
    Γ ⊢[PRAAx] R₁ ≐ R₂ ⋏ X₁ ≐ X₂ ⋏ Ew₁ ≐ Ew₂ := by
  intro R₁ R₂ X₁ X₂ Ew₁ Ew₂
  have hR : Γ ⊢[PRAAx] R₁ ≐ R₂ := by
    dsimp only [R₁, R₂]
    ipra_rw [hq] using [subst_generatorRelation, subst_substitutionVector, subst_coeffScale]
  have hX : Γ ⊢[PRAAx] X₁ ≐ X₂ := by
    dsimp only [X₁, X₂]
    ipra_rw [hq, hR] using [subst_packedEval, subst_basis]
  have hEw : Γ ⊢[PRAAx] Ew₁ ≐ Ew₂ := by
    dsimp only [Ew₁, Ew₂]
    ipra_rw [hq, hR] using [subst_towerWordResidual, subst_wordTable]
  exact .andI hR (.andI hX hEw)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem four_site_sources_q_congr (q' R' X' Ew' R X Ew S W B P : PTm n)
    (hq : Γ ⊢[PRAAx] q' ≐ pw three (num 8))
    (hR : Γ ⊢[PRAAx] R' ≐ R) (hX : Γ ⊢[PRAAx] X' ≐ X) (hEw : Γ ⊢[PRAAx] Ew' ≐ Ew) :
    Γ ⊢[PRAAx]
      perturbedWordSource three four four (num 32) R' S X' four W B Ew' ≐
        perturbedWordSource three four four (num 32) R S X four W B Ew ⋏
      extendedSource three four four (num 32) R' S X' (wordTable four four q' (num 32) W) P ≐
        extendedSource three four four (num 32) R S X
          (wordTable four four (pw three (num 8)) (num 32) W) P := by
  refine .andI ?_ ?_
  · dsimp only [perturbedWordSource, extendedSource]
    ipra_rw [hR] using [subst_jetMul, subst_jetExponential, subst_jetAct, subst_coeffPower]
    ipra_rw [hX] using [subst_jetExponential, subst_jetAct, subst_coeffPower]
    ipra_rw [hEw] using [subst_jetExponential, subst_jetAdd, subst_jetAct, subst_wordTable]
  · dsimp only [extendedSource]
    ipra_rw [hR] using [subst_jetMul, subst_jetExponential]
    ipra_rw [hX] using [subst_jetExponential]
    ipra_rw [hq] using [subst_jetMul, subst_wordTable]

/-- Concrete four-site (`p = 3, H = 5, D = 8, d = 4, L = 4, F = 32, k = 8`) original-packet
instantiation uniting `four_site_tower_packet_p3_H5` and `tower_source_original_packet`. -/
theorem four_site_tower_original_packet_p3_H5 [PackedMonicCoefficients]
    (N S S0 T T₀ U0 V S₂ P B W j l : PTm n)
    (size : Γ ⊢[PRAAx] lt (succ (num 32)) N)
    (inv :
      let A := cyclotomic5Seq N
      let q := pw three (num 8)
      let R := generatorRelation q (num 32)
        (substitutionVector q (num 32) N A (num 8) (coeffScale q (num 32) three U0))
      Γ ⊢[PRAAx] coeffMul q (num 32) R S U0 V ≐ coeffUnit q (num 32) R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT four four) (pw three (num 8)) (num 32)
      (wordLength four four) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four) P
      (wordBlock four four * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw three (num 8)) (num 32) (wordLength four four)
      (jetZero (pw three (num 8)) (num 32) (wordLength four four)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow four four (pw three (num 8)) (num 32) B two)
    (same :
      let A := cyclotomic5Seq N
      let q := pw three (num 8)
      let rI := generatorRelation three (num 16)
        (substitutionVector three (num 16) N A four (coeffZero three (num 16)))
      let xI := pairT (pairT three (num 32))
        (packedEvalData three (num 16) rI T (basis three (num 16) one) (num 32))
      Γ ⊢[PRAAx]
        jetMap (composeBody projectBody packedEvalBody) (wordLength four four) xI P ≐
        jetMap (composeBody projectBody packedEvalBody) (wordLength four four) xI
          (wordTable four four q (num 32) B)) :
    let A := cyclotomic5Seq N
    let q := pw three (num 8)
    let R0 := generatorRelation q four (residueVector q four A)
    let Z_k := basis three four one
    let w0 := coeffScale q four one Z_k
    let Z_E := nthRootIter q four R0 S0 (coeffUnit q four R0 S0) (num 5) w0
      (coeffScale q four two w0) (num 8)
    let R := generatorRelation q (num 32)
      (substitutionVector q (num 32) N A (num 8) (coeffScale q (num 32) three U0))
    let u0 := packedEval q (num 32) R S (basis q (num 32) one) four cyclotomic5SepSeq
    let W_rt := newtonRoot q (num 32) R S (num 5) A (basis q (num 32) one) u0 (num 8 * num 8)
    let Z_𝒜 := packedEval q (num 32) R S W_rt four Z_E
    let rI := generatorRelation three (num 16)
      (substitutionVector three (num 16) N A four (coeffZero three (num 16)))
    let xI := pairT (pairT three (num 32))
      (packedEvalData three (num 16) rI T (basis three (num 16) one) (num 32))
    let wI := coeffPower three (num 16) rI T (basis three (num 16) one) (pw three (four * one))
    let X := packedEval q (num 32) R S (basis q (num 32) one) (succ four) A
    let Ew := towerWordResidual three q (num 32) R S S₂ N A four four four (num 16) V four four P
      (wordTable four four q (num 32) B)
    let Y := perturbedWordSource three four four (num 32) R S X four W B Ew
    let Y₀ := extendedSource three four four (num 32) R S X (wordTable four four q (num 32) W) P
    Γ ⊢[PRAAx]
      lt R (pw q (num 32)) ⋏
      coeffPower q (num 32) R S X (num 8) ≐ coeffScale q (num 32) three U0 ⋏
      coeffMul q (num 32) R S U0 V ≐ coeffUnit q (num 32) R S ⋏
      coeffHom packedEvalBody q four R0 S0 q (num 32) R S (packedEvalData q (num 32) R S W_rt four) ⋏
      coeffScale q (num 32) one Z_𝒜 ≐ Z_𝒜 ⋏
      coeffPower q (num 32) R S Z_𝒜 (num 5) ≐ coeffUnit q (num 32) R S ⋏
      separatedPowers q (num 32) R S Z_𝒜 (num 5) ⋏
      inst2 (composeBody projectBody packedEvalBody) Z_𝒜 xI ≐
        packedEval three (num 16) rI T wI four Z_k ⋏
      wordLow four four q (num 32) Ew two ⋏
      Y ≐ Y₀ ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j l ≐
        WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y₀ j l := by
  intro A q R0 Z_k w0 Z_E R u0 W_rt Z_𝒜 rI xI wI X Ew Y Y₀
  have hpkt := four_site_tower_packet_p3_H5 N S S0 T T₀ U0 V S₂ size inv
  have h44 : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hq_eq : Γ ⊢[PRAAx] pw (three : PTm n) (four + four) ≐ q := congrAp2 powF h44 (.eqRefl three)
  have hqc := four_site_q_congr (pw three (four + four)) q N S S₂ A U0 V P B hq_eq
  have hR'_eq := hqc.andE₁
  have hX'_eq := hqc.andE₂.andE₁
  have hEw'_eq := hqc.andE₂.andE₂
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := OrderTactics.num_le_num (a := 2) (b := 3) (by omega)
  have hd1 : Γ ⊢[PRAAx] le one (four : PTm n) := Common.one_le_succ three
  have hF : Γ ⊢[PRAAx] le two (num 32 : PTm n) := OrderTactics.num_le_num (a := 2) (b := 32) (by omega)
  have hFD : Γ ⊢[PRAAx] (num 8 : PTm n) * four ≐ num 32 := by apply deriveNat; ipra_simps; norm_num
  have hG : Γ ⊢[PRAAx] le two (num 16 : PTm n) := OrderTactics.num_le_num (a := 2) (b := 16) (by omega)
  have hGI : Γ ⊢[PRAAx] (four : PTm n) * four ≐ num 16 := by apply deriveNat; ipra_simps; norm_num
  have haN : Γ ⊢[PRAAx] lt (four : PTm n) N :=
    let h5 : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ four := by apply deriveNat; ipra_simps; norm_num
    let h33 : Γ ⊢[PRAAx] (num 33 : PTm n) ≐ succ (num 32) := by apply deriveNat; ipra_simps; norm_num
    le_trans (le_congr h5 h33 (OrderTactics.num_le_num (a := 5) (b := 33) (by omega))) (le_of_lt size)
  have hlt1 : Γ ⊢[PRAAx] lt (one : PTm n) (pw three (four + four)) :=
    lt_congr (.eqRefl one) hq_eq.eqSymm
      (lt_congr (.eqRefl one) four_site_3_pow_8.eqSymm
        (lt_of_lt_of_le (num_lt_of_lt 1 81 (by omega))
          (le_congr (Common.mul_one_right _) (.eqRefl _)
            (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80)))))))
  have hlead' : Γ ⊢[PRAAx] rem (entry A four) (pw three (four + four)) ≐ one :=
    (congrAp2 remF (monic_word_seq_top three four (num 40) N haN) (.eqRefl _)).eqTrans
      (Division.div_mod_of_lt (Common.pos_pw (Common.succ_pos two) (four + four)) hlt1).andE₂
  have hhigh' := monic_word_seq_high_dvd (Γ := Γ) three four (num 40) N (pw three (four + four))
  have inv' : Γ ⊢[PRAAx]
      coeffMul (pw three (four + four)) (num 32)
        (generatorRelation (pw three (four + four)) (num 32)
          (substitutionVector (pw three (four + four)) (num 32) N A (num 8)
            (coeffScale (pw three (four + four)) (num 32) three U0)))
        S U0 V ≐
      coeffUnit (pw three (four + four)) (num 32)
        (generatorRelation (pw three (four + four)) (num 32)
          (substitutionVector (pw three (four + four)) (num 32) N A (num 8)
            (coeffScale (pw three (four + four)) (num 32) three U0)))
        S := by
    ipra_rw [hR'_eq] using [subst_coeffMul, subst_coeffUnit]
    ipra_rw [hq_eq] using [subst_coeffMul, subst_coeffUnit]
    exact inv
  have supp' : Γ ⊢[PRAAx]
      jetSupport wordMask (pairT four four) (pw three (four + four)) (num 32)
        (wordLength four four) P := by
    ipra_rw [hq_eq] using [subst_jetSupport]
    exact supp
  have low' : Γ ⊢[PRAAx]
      jetVanish (pw three (four + four)) (num 32) (wordLength four four) P
        (wordBlock four four * two) := by
    ipra_rw [hq_eq] using [subst_jetVanish]
    exact low
  have norm' : Γ ⊢[PRAAx]
      jetAdd (pw three (four + four)) (num 32) (wordLength four four)
        (jetZero (pw three (four + four)) (num 32) (wordLength four four)) P ≐ P := by
    ipra_rw [hq_eq] using [subst_jetAdd, subst_jetZero]
    exact norm
  have other' : Γ ⊢[PRAAx] wordLow four four (pw three (four + four)) (num 32) B two := by
    ipra_rw [hq_eq] using [subst_wordLow]
    exact other
  have same' : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength four four) xI P ≐
      jetMap (composeBody projectBody packedEvalBody) (wordLength four four) xI
        (wordTable four four (pw three (four + four)) (num 32) B) := by
    ipra_rw [hq_eq] using [subst_jetMap, subst_wordTable]
    exact same
  have hsrc := tower_source_original_packet three four four (num 32) (num 16) N A (num 8) four four
    four S T U0 V S₂ P B W j l hp3 hd1 hF hFD size hG hGI h44 haN hlead' hhigh'
    inv' supp' low' norm' other' same'
  have hEw : Γ ⊢[PRAAx] wordLow four four q (num 32) Ew two := by
    have h1 := hsrc.andE₂.andE₂.andE₂.andE₂.andE₁
    ipra_rw [hEw'_eq] at h1 using [subst_wordLow]
    ipra_rw [hq_eq] at h1 using [subst_wordLow]
    exact h1
  have hsc := four_site_sources_q_congr (pw three (four + four)) _ _ _ R X Ew S W B P
    hq_eq hR'_eq hX'_eq hEw'_eq
  have hY : Γ ⊢[PRAAx] Y ≐ Y₀ :=
    hsc.andE₁.eqSymm.eqTrans (hsrc.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans hsc.andE₂)
  have hread := WordRead.normalized_read_congr three (num 8) four four (num 32) R S X V Y Y₀ j l hY
  exact .andI hpkt.andE₁ (.andI hpkt.andE₂.andE₁ (.andI hpkt.andE₂.andE₂.andE₁
    (.andI hpkt.andE₂.andE₂.andE₂.andE₁ (.andI hpkt.andE₂.andE₂.andE₂.andE₂.andE₁
      (.andI hpkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI hpkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
          (.andI hpkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
            (.andI hEw (.andI hY hread)))))))))

/-- Transport the all-35 word read theorem (`four_site_all35_normalized_read_p3_H5`) across any
two-sided `monic_presentation_iso` `(3^8, 32, R_alt, S_alt) ↔ (3^8, 32, R_tower, S_tower)`. -/
theorem four_site_monic_iso_all35_original_packet_p3_H5 (Ψ₀ : PTm 2)
    (R_alt S_alt R_tower S_tower X_to z₀ X_tower U_tower V_tower W_d A a w_c a_c m j l : PTm n)
    (hR_alt : Γ ⊢[PRAAx] lt R_alt (pw (pw three (num 8)) (num 32)))
    (hR_tower : Γ ⊢[PRAAx] lt R_tower (pw (pw three (num 8)) (num 32)))
    (root_iso :
      let q := pw three (num 8)
      Γ ⊢[PRAAx] packedEval q (num 32) R_tower S_tower X_to (num 32)
        (coeffPower q (num 32) R_alt S_alt (basis q (num 32) one) (num 32)) ≐
        coeffPower q (num 32) R_tower S_tower X_to (num 32))
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ three (pw three (num 8)) (num 32) R_tower S_tower X_to z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ three (pw three (num 8)) (num 32) R_tower S_tower X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ three (num 32) z₀)
    (hm : Γ ⊢[PRAAx] le one m)
    (root_tower : Γ ⊢[PRAAx]
      coeffPower (pw three (num 8)) (num 32) R_tower S_tower X_tower (num 8) ≐
      coeffScale (pw three (num 8)) (num 32) three U_tower)
    (inv_tower : Γ ⊢[PRAAx]
      coeffMul (pw three (num 8)) (num 32) R_tower S_tower U_tower V_tower ≐
      coeffUnit (pw three (num 8)) (num 32) R_tower S_tower)
    (hw : Γ ⊢[PRAAx] word four four j four)
    (hWd : Γ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four) W_d
      (wordBlock four four * four))
    (hA : Γ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four) A a)
    (ha_block : Γ ⊢[PRAAx] le (wordBlock four four) a)
    (ha_two : Γ ⊢[PRAAx] lt (wordIndex four four j four) (a * two))
    (hw_entry : Γ ⊢[PRAAx] entry W_d (wordIndex four four j four) ≐
      coeffScale (pw three (num 8)) (num 32) w_c
        (coeffPower (pw three (num 8)) (num 32) R_tower S_tower X_tower four))
    (ha_entry : Γ ⊢[PRAAx] entry A (wordIndex four four j four) ≐
      coeffScale (pw three (num 8)) (num 32) a_c
        (coeffUnit (pw three (num 8)) (num 32) R_tower S_tower))
    (hrouted : Γ ⊢[PRAAx] fourSiteRouted j ⟶
      rem w_c (pw three (num 8)) ≐ zero ⋏
      rem a_c (pw three (num 8)) ≐ rem (pred (pw three (num 8)) * c2362) (pw three (num 8)))
    (hnonrouted : Γ ⊢[PRAAx] neg (fourSiteRouted j) ⟶
      dvd (pw three four) (pw three four * w_c + pw three three * a_c)) :
    let q := pw three (num 8)
    let N := wordLength four four
    let W_jet := jetAdd q (num 32) N (jetUnit q (num 32) R_tower S_tower N) W_d
    let E_jet := jetExponential three (num 8) (num 32) R_tower S_tower X_tower four N A m
    let Y_tower := jetMul q (num 32) R_tower S_tower N W_jet E_jet
    let bwdData := padicLiftParam three q (num 32) R_tower S_tower X_to z₀ (num 8)
    let X_alt := inst2 (padicLiftBody Ψ₀) X_tower bwdData
    let V_alt := inst2 (padicLiftBody Ψ₀) V_tower bwdData
    let Y_alt := jetMap (padicLiftBody Ψ₀) N bwdData Y_tower
    Γ ⊢[PRAAx]
      integral three (multiply (natCode q) (fourSiteTarget j)) ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R_alt S_alt X_alt V_alt Y_alt j l ≐
        entry (clearedScalar three four (num 32) R_alt S_alt (fourSiteTarget j)) l ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R_alt S_alt X_alt V_alt Y_alt j zero ≐
        select (fourSiteEdge j) zero c4374 := by
  intro q N W_jet E_jet Y_tower bwdData X_alt V_alt Y_alt
  have h44 : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hq_eq : Γ ⊢[PRAAx] pw (three : PTm n) (four + four) ≐ q := congrAp2 powF h44 (.eqRefl three)
  have hR_alt' : Γ ⊢[PRAAx] lt R_alt (pw (pw three (four + four)) (num 32)) :=
    lt_congr (.eqRefl R_alt) (congrAp2 powF (.eqRefl (num 32)) hq_eq.eqSymm) hR_alt
  have hR_tower' : Γ ⊢[PRAAx] lt R_tower (pw (pw three (four + four)) (num 32)) :=
    lt_congr (.eqRefl R_tower) (congrAp2 powF (.eqRefl (num 32)) hq_eq.eqSymm) hR_tower
  have root_iso' : Γ ⊢[PRAAx]
      packedEval (pw three (four + four)) (num 32) R_tower S_tower X_to (num 32)
        (coeffPower (pw three (four + four)) (num 32) R_alt S_alt
          (basis (pw three (four + four)) (num 32) one) (num 32)) ≐
      coeffPower (pw three (four + four)) (num 32) R_tower S_tower X_to (num 32) := by
    ipra_rw [hq_eq] using [subst_packedEval, subst_coeffPower, subst_basis]
    exact root_iso
  have hright' : Γ ⊢[PRAAx]
      modPRightInv Ψ₀ three (pw three (four + four)) (num 32) R_tower S_tower X_to z₀ := by
    ipra_rw [hq_eq] using [subst_modPRightInv]
    exact hright
  have hleft' : Γ ⊢[PRAAx]
      modPLeftInv Ψ₀ three (pw three (four + four)) (num 32) R_tower S_tower X_to z₀ := by
    ipra_rw [hq_eq] using [subst_modPLeftInv]
    exact hleft
  let bwd' := padicLiftParam three (pw three (four + four)) (num 32) R_tower S_tower X_to z₀ (four + four)
  have hbwd_eq : Γ ⊢[PRAAx] bwd' ≐ bwdData := by
    dsimp only [bwd', bwdData]
    ipra_rw [h44] using [subst_padicLiftParam, pw]
  have hX_alt : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) X_tower bwd' ≐ X_alt :=
    congrInst2 (padicLiftBody Ψ₀) (.eqRefl X_tower) hbwd_eq
  have hV_alt : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) V_tower bwd' ≐ V_alt :=
    congrInst2 (padicLiftBody Ψ₀) (.eqRefl V_tower) hbwd_eq
  have hY_alt : Γ ⊢[PRAAx] jetMap (padicLiftBody Ψ₀) N bwd' Y_tower ≐ Y_alt := by
    dsimp only [Y_alt]
    ipra_rw [hbwd_eq] using [subst_jetMap]
  have hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (num 32)) ⟶
      WordRead.normalizedRead (Syn.shift three) (Syn.shift (num 8)) (Syn.shift four)
        (Syn.shift four) (Syn.shift (num 32)) (Syn.shift R_tower) (Syn.shift S_tower)
        (Syn.shift X_tower) (Syn.shift V_tower) (Syn.shift Y_tower) (Syn.shift j) (var 0) ≐
      entry (clearedScalar (Syn.shift three) (Syn.shift four) (Syn.shift (num 32))
        (Syn.shift R_tower) (Syn.shift S_tower) (Syn.shift (fourSiteTarget j))) (var 0)) := by
    refine .allI ?_
    refine .impI ?_
    let Γ₁ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift (num 32)) :: List.map Fm.shift Γ
    have hm1 : Γ₁ ⊢[PRAAx] le one (Syn.shift m) := by
      simpa [Fm.shift, Syn.shift] using hm.shift.wk
    have hR1 : Γ₁ ⊢[PRAAx] lt (Syn.shift R_tower) (pw (pw three (num 8)) (num 32)) := by
      simpa [Fm.shift, Syn.shift] using hR_tower.shift.wk
    have hroot1 : Γ₁ ⊢[PRAAx]
        coeffPower (pw three (num 8)) (num 32) (Syn.shift R_tower) (Syn.shift S_tower)
          (Syn.shift X_tower) (num 8) ≐
        coeffScale (pw three (num 8)) (num 32) three (Syn.shift U_tower) := by
      simpa [Fm.shift, Syn.shift] using root_tower.shift.wk
    have hinv1 : Γ₁ ⊢[PRAAx]
        coeffMul (pw three (num 8)) (num 32) (Syn.shift R_tower) (Syn.shift S_tower)
          (Syn.shift U_tower) (Syn.shift V_tower) ≐
        coeffUnit (pw three (num 8)) (num 32) (Syn.shift R_tower) (Syn.shift S_tower) := by
      simpa [Fm.shift, Syn.shift] using inv_tower.shift.wk
    have hw1 : Γ₁ ⊢[PRAAx] word four four (Syn.shift j) four := by
      simpa [Fm.shift, Syn.shift] using hw.shift.wk
    have hWd1 : Γ₁ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four)
        (Syn.shift W_d) (wordBlock four four * four) := by
      simpa [Fm.shift, Syn.shift, subst_wordLength, subst_wordBlock] using hWd.shift.wk
    have hA1 : Γ₁ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four)
        (Syn.shift A) (Syn.shift a) := by
      simpa [Fm.shift, Syn.shift, subst_wordLength] using hA.shift.wk
    have hab1 : Γ₁ ⊢[PRAAx] le (wordBlock four four) (Syn.shift a) := by
      simpa [Fm.shift, Syn.shift, subst_wordBlock] using ha_block.shift.wk
    have ha21 : Γ₁ ⊢[PRAAx] lt (wordIndex four four (Syn.shift j) four) (Syn.shift a * two) := by
      simpa [Fm.shift, Syn.shift, subst_wordIndex] using ha_two.shift.wk
    have hwe1 : Γ₁ ⊢[PRAAx] entry (Syn.shift W_d) (wordIndex four four (Syn.shift j) four) ≐
        coeffScale (pw three (num 8)) (num 32) (Syn.shift w_c)
          (coeffPower (pw three (num 8)) (num 32) (Syn.shift R_tower) (Syn.shift S_tower)
            (Syn.shift X_tower) four) := by
      simpa [Fm.shift, Syn.shift, subst_wordIndex] using hw_entry.shift.wk
    have hae1 : Γ₁ ⊢[PRAAx] entry (Syn.shift A) (wordIndex four four (Syn.shift j) four) ≐
        coeffScale (pw three (num 8)) (num 32) (Syn.shift a_c)
          (coeffUnit (pw three (num 8)) (num 32) (Syn.shift R_tower) (Syn.shift S_tower)) := by
      simpa [Fm.shift, Syn.shift, subst_wordIndex] using ha_entry.shift.wk
    have hrt1 : Γ₁ ⊢[PRAAx] fourSiteRouted (Syn.shift j) ⟶
        rem (Syn.shift w_c) (pw three (num 8)) ≐ zero ⋏
        rem (Syn.shift a_c) (pw three (num 8)) ≐
          rem (pred (pw three (num 8)) * c2362) (pw three (num 8)) := by
      simpa [Fm.shift, Syn.shift, fourSiteRouted, subst_c140, subst_c400, subst_c2362] using
        hrouted.shift.wk
    have hnr1 : Γ₁ ⊢[PRAAx] neg (fourSiteRouted (Syn.shift j)) ⟶
        dvd (pw three four) (pw three four * Syn.shift w_c + pw three three * Syn.shift a_c) := by
      simpa [Fm.shift, Syn.shift, fourSiteRouted, subst_c140, subst_c400] using hnonrouted.shift.wk
    have hall35 := four_site_all35_normalized_read_p3_H5
      (Syn.shift R_tower) (Syn.shift S_tower) (Syn.shift X_tower) (Syn.shift U_tower)
      (Syn.shift V_tower) (Syn.shift W_d) (Syn.shift A) (Syn.shift a) (Syn.shift w_c)
      (Syn.shift a_c) (Syn.shift m) (Syn.shift j) (var 0)
      hm1 hR1 hroot1 hinv1 hw1 hWd1 hA1 hab1 ha21 hwe1 hae1 hrt1 hnr1
    dsimp only [WordRead.normalizedRead, clearedScalar, Y_tower, W_jet, E_jet, N, q] at hall35 ⊢
    simpa [Γ₁, Syn.shift, three, four, pw, subst_degreeFactor, subst_wordIndex, subst_wordLength,
      subst_jetMul, subst_jetAdd, subst_jetUnit, subst_jetExponential, subst_fourSiteTarget] using
      hall35.andE₂.andE₁
  have hp3 : Γ ⊢[PRAAx] le two (three : PTm n) := OrderTactics.num_le_num (a := 2) (b := 3) (by omega)
  have hd1 : Γ ⊢[PRAAx] le one (four : PTm n) := Common.one_le_succ three
  have hF : Γ ⊢[PRAAx] le two (num 32 : PTm n) := OrderTactics.num_le_num (a := 2) (b := 32) (by omega)
  have hiso := monic_presentation_iso_normalized_read Ψ₀ three (num 8) four four (num 32)
    R_alt S_alt R_tower S_tower X_to z₀ X_tower V_tower Y_tower X_alt V_alt Y_alt j l
    (fourSiteTarget j) hp3 hd1 hF hR_alt' hR_tower' root_iso' hright' hleft' hzero hw
    hX_alt hV_alt hY_alt hall
  have hbase0 := four_site_all35_normalized_read_p3_H5 R_tower S_tower X_tower U_tower V_tower
    W_d A a w_c a_c m j zero hm hR_tower root_tower inv_tower hw hWd hA ha_block ha_two hw_entry
    ha_entry hrouted hnonrouted
  have h0_alt := hiso.andE₂.andE₂.andE₂.eqTrans hbase0.andE₂.andE₂
  exact .andI hbase0.andE₁ (.andI hiso.andE₂.andE₁ h0_alt)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- Exact `3`-adic valuation separation for any coordinate-0 word read agreeing with
`select (fourSiteEdge j) zero c4374`: `3^7 ∥ 4374` on routed words and `0` on nonrouted words. -/
theorem four_site_routed_valuation_exact_p3_H5 (j r : PTm n)
    (hr : Γ ⊢[PRAAx] r ≐ select (fourSiteEdge j) zero c4374) :
    Γ ⊢[PRAAx]
      (fourSiteRouted j ⟶
        r ≐ c4374 ⋏ dvd (pw three (num 7)) r ⋏ neg (dvd (pw three (num 8)) r) ⋏ neg (r ≐ zero)) ⋏
      (neg (fourSiteRouted j) ⟶
        r ≐ zero ⋏ dvd (pw three (num 8)) r) := by
  refine .andI (.impI ?_) (.impI ?_)
  · let Δr : List (Fm PTm n) := fourSiteRouted j :: Γ
    have hr_lt : Δr ⊢[PRAAx] fourSiteRouted j := Prf.hyp0
    have hedge1 : Δr ⊢[PRAAx] fourSiteEdge j ≐ one := by
      unfold fourSiteEdge
      ipra_cases (eq_or_ne j (num 8)) as [h8, hne8] with [hr_lt]
      · exact select_one _ _ _ (eqb_of_eq h8)
      · ipra_rw [select_zero _ _ _ (eqb_of_ne hne8)] using [subst_select]
        ipra_cases (eq_or_ne j (num 76)) as [h76, hne76] with [hr_lt, hne8]
        · exact select_one _ _ _ (eqb_of_eq h76)
        · ipra_rw [select_zero _ _ _ (eqb_of_ne hne76)] using [subst_select]
          ipra_cases (eq_or_ne j c140) as [h140, hne140] with [hr_lt, hne8, hne76]
          · exact select_one _ _ _ (eqb_of_eq h140)
          · ipra_rw [select_zero _ _ _ (eqb_of_ne hne140)] using [subst_select]
            ipra_cases (eq_or_ne j c400) as [h400, hne400] with [hr_lt, hne8, hne76, hne140]
            · exact select_one _ _ _ (eqb_of_eq h400)
            · have h76_or := Prf.orE hr_lt (Prf.botE _ (hne8.wk.impE Prf.hyp0)) Prf.hyp0
              have h140_or := Prf.orE h76_or (Prf.botE _ (hne76.wk.impE Prf.hyp0)) Prf.hyp0
              have h400_or := Prf.orE h140_or (Prf.botE _ (hne140.wk.impE Prf.hyp0)) Prf.hyp0
              exact Prf.botE _ (hne400.impE h400_or)
    have hr_val : Δr ⊢[PRAAx] r ≐ c4374 := by
      have hs := select_one one zero c4374 (.eqRefl one) (Γ := Δr)
      refine hr.wk.eqTrans (Prf.eqTrans ?_ hs)
      ipra_rw [hedge1] using [subst_select]
    have hp7 : Δr ⊢[PRAAx] dvd (pw three (num 7)) r := by
      have pos7 : Δr ⊢[PRAAx] pw (three : PTm n) (num 7) ≐ succ (pred (pw three (num 7))) :=
        Common.pos_pw (Common.succ_pos two) (num 7)
      have hc : Δr ⊢[PRAAx] (c4374 : PTm n) ≐ pw three (num 7) * two := mul_comm two (pw three (num 7))
      exact dvd_congr (hr_val.eqTrans hc).eqSymm (dvd_mul' pos7 two (dvd_self' pos7))
    have hneq0 : Δr ⊢[PRAAx] neg (r ≐ zero) := by
      refine .impI ?_
      exact (four_site_packed_1836_check (Γ := Γ)).andE₂.andE₂.andE₂.andE₂.wk.wk.impE
        (hr_val.wk.eqSymm.eqTrans Prf.hyp0)
    have hnd8 : Δr ⊢[PRAAx] neg (dvd (pw three (num 8)) r) := by
      refine .impI ?_
      let Δr2 : List (Fm PTm n) := dvd (pw three (num 8)) r :: Δr
      have posq : Δr2 ⊢[PRAAx] pw (three : PTm n) (num 8) ≐ succ (pred (pw three (num 8))) :=
        Common.pos_pw (Common.succ_pos two) (num 8)
      have hpos7 : Δr2 ⊢[PRAAx] le one (pw (three : PTm n) (num 7)) :=
        Common.one_le_of_pos (Common.pos_pw (Common.succ_pos two) (num 7))
      have hp8_eq : Δr2 ⊢[PRAAx] pw (three : PTm n) (num 8) ≐ three * pw three (num 7) := by
        have h8s : Δr2 ⊢[PRAAx] (num 8 : PTm n) ≐ succ (num 7) := by apply deriveNat; ipra_simps; norm_num
        exact (congrAp2 powF h8s (.eqRefl three)).eqTrans
          ((pw_succ three (num 7)).eqTrans (mul_comm (pw three (num 7)) three))
      have hlt : Δr2 ⊢[PRAAx] lt c4374 (pw (three : PTm n) (num 8)) :=
        lt_congr (.eqRefl c4374) hp8_eq.eqSymm
          (Order.mul_lt_mul_right hpos7 (num_lt_of_lt 2 3 (by omega)))
      have hrem_c : Δr2 ⊢[PRAAx] rem c4374 (pw (three : PTm n) (num 8)) ≐ c4374 :=
        (Division.div_mod_of_lt posq hlt).andE₂
      have hc_zero : Δr2 ⊢[PRAAx] (c4374 : PTm n) ≐ zero :=
        hrem_c.eqSymm.eqTrans ((congrAp2 remF hr_val.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0)
      exact (four_site_packed_1836_check (Γ := Γ)).andE₂.andE₂.andE₂.andE₂.wk.wk.impE hc_zero
    exact .andI hr_val (.andI hp7 (.andI hnd8 hneq0))
  · let Δn : List (Fm PTm n) := neg (fourSiteRouted j) :: Γ
    have hne8 : Δn ⊢[PRAAx] neg (j ≐ num 8) :=
      .impI (Prf.hyp0.wk.impE (.orI₁ Prf.hyp0))
    have hne76 : Δn ⊢[PRAAx] neg (j ≐ num 76) :=
      .impI (Prf.hyp0.wk.impE (.orI₂ (.orI₁ Prf.hyp0)))
    have hne140 : Δn ⊢[PRAAx] neg (j ≐ c140) :=
      .impI (Prf.hyp0.wk.impE (.orI₂ (.orI₂ (.orI₁ Prf.hyp0))))
    have hne400 : Δn ⊢[PRAAx] neg (j ≐ c400) :=
      .impI (Prf.hyp0.wk.impE (.orI₂ (.orI₂ (.orI₂ Prf.hyp0))))
    have hedge0 : Δn ⊢[PRAAx] fourSiteEdge j ≐ zero := by
      unfold fourSiteEdge
      ipra_rw [select_zero _ _ _ (eqb_of_ne hne8)] using [subst_select]
      ipra_rw [select_zero _ _ _ (eqb_of_ne hne76)] using [subst_select]
      ipra_rw [select_zero _ _ _ (eqb_of_ne hne140)] using [subst_select]
      exact select_zero _ _ _ (eqb_of_ne hne400)
    have hr_zero : Δn ⊢[PRAAx] r ≐ zero := by
      have hs := select_zero zero zero c4374 (.eqRefl zero) (Γ := Δn)
      refine hr.wk.eqTrans (Prf.eqTrans ?_ hs)
      ipra_rw [hedge0] using [subst_select]
    have hdvd8 : Δn ⊢[PRAAx] dvd (pw three (num 8)) r :=
      dvd_congr hr_zero.eqSymm (rem_zero (pw three (num 8)))
    exact .andI hr_zero hdvd8

end FourSiteConcrete

#print axioms split_gap_nat
#print axioms split_gap_add
#print axioms tower_source_original_packet
#print axioms tower_source_original_packet_residue
#print axioms tower_source_monic_iso_original_packet
#print axioms four_site_tower_original_packet_p3_H5
#print axioms four_site_monic_iso_all35_original_packet_p3_H5
#print axioms four_site_routed_valuation_exact_p3_H5

end LeanProofs.IPRA.Algebra.FiniteSeries
