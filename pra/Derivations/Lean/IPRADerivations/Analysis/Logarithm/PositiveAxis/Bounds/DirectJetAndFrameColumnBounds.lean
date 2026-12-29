import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankGramPriceCancellation
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SampledWitnessQuotientComparison
import IPRADerivations.Combinatorics.FactorialGrowth

/-! # Direct jet product bounds and diagram-column frame lower bounds

Extracts and generalizes `TerminalRateDiagramPrice.at_price`,
`TerminalRateJetDirect.at_sample`, and `OrdinaryQueryFrameLower.{frame_column, frame_lower}`
to arbitrary arity `n` strictly outside `GRH/` with zero `GRH/` imports:
1. `diagramNumerator`, `diagramDenominator`, `under_diagram_product`.
2. `directJetDenominator`, `directJetNumerator`, `directJetDenominator_pos`,
   `directJetNumerator_pos`, `under_direct_jet_sample`, `direct_sampledLiftOrder_gram_upper`.
3. `sourceAllowance20`, `frame_column_monotone`, `frame_lower_of_diagram_column_aux`,
   `frame_lower_of_diagram_column_balanced`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.DirectJetAndFrameColumnBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.Combinatorics.FactorialGrowth (fact_mono)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice)
open CompensatedLiftAndSampledWitness (diagramPrice sampledLiftOrder scaledJet)
open GammaEulerMesh (factorial_positive)
open GeneralRankGramPriceCancellation
  (frame_lower_of_signedBlockPrice_aux frame_lower_of_signedBlockPrice_balanced)
open Products (fact)
open RationalLogarithmRate
  (harmonicUpper power product under under_congr under_harmonic_pair under_harmonic_powers
   under_harmonic_ratio under_mono under_nat_harmonic)
open SampledWitnessQuotientComparison (sampledLiftOrder_gram_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Diagram product bound (generalizing `TerminalRateDiagramPrice`)
-- ============================================================================

def diagramNumerator (Z I D p_lvl E S h piDen_i : PTm n) : PTm n :=
  pw Z E * pw (I * piDen_i) (E * S) * pw D S * pw p_lvl (E * h)

def diagramDenominator (p_lvl E S d piNum_i : PTm n) : PTm n :=
  pw (two * piNum_i) (E * S) * pw p_lvl (E * d)

theorem under_diagram_product
    (Z I D p_lvl E S h d n_cnt R_diag J_rows V M L cp cn P_pi Q_pi piNum_i piDen_i : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] le one I)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p_lvl)
    (hP_pi : Γ ⊢[PRAAx] le one P_pi) (hQ_pi : Γ ⊢[PRAAx] le one Q_pi)
    (hpi_num : Γ ⊢[PRAAx] le one (two * piNum_i)) (hpi_den : Γ ⊢[PRAAx] le one piDen_i)
    (hpi_cross : Γ ⊢[PRAAx] le (piDen_i * P_pi) ((two * piNum_i) * Q_pi))
    (fi : Γ ⊢[PRAAx] le (M * succ I) L) (fd : Γ ⊢[PRAAx] le (M * succ D) L)
    (fp : Γ ⊢[PRAAx] le (M * succ p_lvl) L)
    (fP : Γ ⊢[PRAAx] le (M * succ P_pi) L) (fQ : Γ ⊢[PRAAx] le (M * succ Q_pi) L)
    (rows : Γ ⊢[PRAAx] under Z one (M * fact L) (ZT.ofNat (M * J_rows + fact L * n_cnt)))
    (sum : Γ ⊢[PRAAx] R_diag ≐ E * J_rows + S * V)
    (paid : Γ ⊢[PRAAx]
      E * cn + E * harmonicLogNumerator M P_pi (fact L) + V ≐
        E * (fact L + cp) +
          (E * (harmonicLogNumerator M I (fact L) + harmonicLogNumerator M Q_pi (fact L)) +
            harmonicLogNumerator M D (fact L))) :
    Γ ⊢[PRAAx] under
      (diagramNumerator Z I D p_lvl E S h piDen_i)
      (diagramDenominator p_lvl E S d piNum_i) (M * fact L)
      (diagramPrice M (fact L) R_diag E S n_cnt h d
        (harmonicLogNumerator M p_lvl (fact L)) cp cn) := by
  have ht := Common.one_le_mul _ _ hm (factorial_positive L)
  have ratio : Γ ⊢[PRAAx] under piDen_i (two * piNum_i) (M * fact L)
      (ZT.ofNat (M * harmonicLogNumerator M Q_pi (fact L) + fact L) -
        ZT.ofNat (M * harmonicLogNumerator M P_pi (fact L))) :=
    under_mono (.andI hpi_den hpi_num) (under_harmonic_ratio hm hQ_pi hP_pi fQ fP) hpi_cross
  have upper (x : PTm n) (hx : Γ ⊢[PRAAx] le one x) (fit : Γ ⊢[PRAAx] le (M * succ x) L) :
      Γ ⊢[PRAAx] under x one (M * fact L) (ZT.ofNat (M * harmonicLogNumerator M x (fact L) + fact L)) :=
    under_nat_harmonic hx hm fit
  have period := under_congr ht (.eqRefl _) (one_mul _) (.eqRefl _) (ZT.derive rfl)
    (product ht (upper I hi fi) ratio)
  have level : Γ ⊢[PRAAx] under (pw p_lvl (E * h)) (pw p_lvl (E * d)) (M * fact L)
      (ZT.ofNat (E * h) * ZT.ofNat (M * harmonicLogNumerator M p_lvl (fact L) + fact L) -
        ZT.ofNat (E * d) * ZT.ofNat (M * harmonicLogNumerator M p_lvl (fact L))) :=
    under_harmonic_powers (E * h) (E * d) hm hp hp fp fp
  have first := product ht (power E ht rows) (power (E * S) ht period)
  have whole := product ht (product ht first (power S ht (upper D hD fd))) level
  refine under_congr ht (.eqRefl _) ?_ (.eqRefl _) ?_ whole
  · unfold diagramDenominator
    ipra_rw [pw_base_one E, pw_base_one S]
    ipra_ring
  · ipra_lc [diagramPrice, harmonicUpper] 𝔞 M * natEq sum.eqSymm + 𝔞 (M * S) * natEq paid.eqSymm

-- ============================================================================
-- Section 2: Direct jet product bound (generalizing `TerminalRateJetDirect`)
-- ============================================================================

def directJetDenominator (b w u f E I D piDen_i : PTm n) : PTm n :=
  let v_off := monus f u
  let S := u * b + v_off * w
  pw (pw (fact b) u * pw (fact w) v_off) E * pw (I * piDen_i) (E * S) * pw D S

def directJetNumerator (E S piNum_i : PTm n) : PTm n :=
  pw (two * piNum_i) (E * S)

theorem directJetDenominator_pos (b w u f E I D piDen_i : PTm n)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le one D)
    (hpi_den : Γ ⊢[PRAAx] le one piDen_i) :
    Γ ⊢[PRAAx] le one (directJetDenominator b w u f E I D piDen_i) :=
  Common.one_le_mul _ _
    (Common.one_le_mul _ _
      (pw_one_le (Common.one_le_mul _ _
        (pw_one_le (factorial_positive b) u) (pw_one_le (factorial_positive w) _)) E)
      (pw_one_le (Common.one_le_mul _ _ hi hpi_den) _))
    (pw_one_le hD _)

theorem directJetNumerator_pos (E S piNum_i : PTm n)
    (hpi_num : Γ ⊢[PRAAx] le one (two * piNum_i)) :
    Γ ⊢[PRAAx] le one (directJetNumerator E S piNum_i) :=
  pw_one_le hpi_num (E * S)

theorem under_direct_jet_sample
    (b w u f I D p_lvl E V M L cp cn P_pi Q_pi piNum_i piDen_i : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] le one I)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p_lvl)
    (hP_pi : Γ ⊢[PRAAx] le one P_pi) (hQ_pi : Γ ⊢[PRAAx] le one Q_pi)
    (hpi_num : Γ ⊢[PRAAx] le one (two * piNum_i)) (hpi_den : Γ ⊢[PRAAx] le one piDen_i)
    (hpi_cross : Γ ⊢[PRAAx] le (piDen_i * P_pi) ((two * piNum_i) * Q_pi))
    (huf : Γ ⊢[PRAAx] le u f) (hwb : Γ ⊢[PRAAx] le w b)
    (fb : Γ ⊢[PRAAx] le (M * succ (fact b)) L)
    (fi : Γ ⊢[PRAAx] le (M * succ I) L) (fd : Γ ⊢[PRAAx] le (M * succ D) L)
    (fp : Γ ⊢[PRAAx] le (M * succ p_lvl) L)
    (fP : Γ ⊢[PRAAx] le (M * succ P_pi) L) (fQ : Γ ⊢[PRAAx] le (M * succ Q_pi) L)
    (paid : Γ ⊢[PRAAx]
      E * cn + E * harmonicLogNumerator M P_pi (fact L) + V ≐
        E * (fact L + cp) +
          (E * (harmonicLogNumerator M I (fact L) + harmonicLogNumerator M Q_pi (fact L)) +
            harmonicLogNumerator M D (fact L))) :
    let v_off := monus f u
    let S := u * b + v_off * w
    let J := u * scaledJet M L E V b + v_off * scaledJet M L E V w
    Γ ⊢[PRAAx] under
      (directJetDenominator b w u f E I D piDen_i)
      (directJetNumerator E S piNum_i) (M * fact L)
      (diagramPrice M (fact L) J E S f zero zero zero cp cn) := by
  intro v_off S J
  let Z := pw (fact b) u * pw (fact w) v_off
  let J_rows := u * harmonicLogNumerator M (fact b) (fact L) +
    v_off * harmonicLogNumerator M (fact w) (fact L)
  have fw : Γ ⊢[PRAAx] le (M * succ (fact w)) L :=
    le_trans (mul_le_mul_left M (Order.succ_le_succ (fact_mono hwb))) fb
  have rows := under_harmonic_pair u v_off f hm (factorial_positive b) (factorial_positive w)
    fb fw (eq_add_of_le huf)
  have hsum : Γ ⊢[PRAAx] J ≐ E * J_rows + S * V := by
    dsimp only [J, J_rows, S, scaledJet]
    ipra_ring
  have hdiag := under_diagram_product Z I D p_lvl E S zero zero f J J_rows V M L cp cn
    P_pi Q_pi piNum_i piDen_i hm hi hD hp hP_pi hQ_pi hpi_num hpi_den hpi_cross
    fi fd fp fP fQ rows hsum paid
  have hunit : Γ ⊢[PRAAx] pw p_lvl (E * zero) ≐ one :=
    (congrAp2 powF (mul_zero E) (.eqRefl p_lvl)).eqTrans (pw_zero _)
  have hcancel (a : PTm n) : Γ ⊢[PRAAx] a * pw p_lvl (E * zero) ≐ a :=
    (congrMul (.eqRefl a) hunit).eqTrans (Common.mul_one_right _)
  exact under_congr (Common.one_le_mul _ _ hm (factorial_positive L)) (hcancel _) (hcancel _)
    (.eqRefl _) (by ipra_lc [diagramPrice]) hdiag

/-- Compose `under_direct_jet_sample` directly with `sampledLiftOrder_gram_upper`. -/
theorem direct_sampledLiftOrder_gram_upper
    (b w u f I D p_lvl E V M_jet L cp cn P_pi Q_pi piNum_i piDen_i : PTm n)
    (k P m v G Q R r_prec : PTm n) (c : ZT n)
    (hb1 : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
    (hr : Γ ⊢[PRAAx] le one r_prec) (rank : Γ ⊢[PRAAx] le k r_prec)
    (mesh : Γ ⊢[PRAAx] le r_prec M_jet)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p_lvl)
    (hP_pi : Γ ⊢[PRAAx] le one P_pi) (hQ_pi : Γ ⊢[PRAAx] le one Q_pi)
    (hpi_num : Γ ⊢[PRAAx] le one (two * piNum_i)) (hpi_den : Γ ⊢[PRAAx] le one piDen_i)
    (hpi_cross : Γ ⊢[PRAAx] le (piDen_i * P_pi) ((two * piNum_i) * Q_pi))
    (huf : Γ ⊢[PRAAx] le u f) (hwb : Γ ⊢[PRAAx] le w b)
    (fb : Γ ⊢[PRAAx] le (M_jet * succ (fact b)) L)
    (fi : Γ ⊢[PRAAx] le (M_jet * succ I) L) (fd : Γ ⊢[PRAAx] le (M_jet * succ D) L)
    (fp : Γ ⊢[PRAAx] le (M_jet * succ p_lvl) L)
    (fP : Γ ⊢[PRAAx] le (M_jet * succ P_pi) L) (fQ : Γ ⊢[PRAAx] le (M_jet * succ Q_pi) L)
    (paid : Γ ⊢[PRAAx]
      E * cn + E * harmonicLogNumerator M_jet P_pi (fact L) + V ≐
        E * (fact L + cp) +
          (E * (harmonicLogNumerator M_jet I (fact L) + harmonicLogNumerator M_jet Q_pi (fact L)) +
            harmonicLogNumerator M_jet D (fact L)))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r_prec * fact L) * c)
      (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G))) :
    let v_off := monus f u
    let S := u * b + v_off * w
    let J := u * scaledJet M_jet L E V b + v_off * scaledJet M_jet L E V w
    let V_coeff := G * (num 64 * R)
    let lift := sampledLiftOrder
      (directJetDenominator b w u f E I D piDen_i)
      (directJetNumerator E S piNum_i) E S G k (P * m * v) Q R c
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V_coeff * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V_coeff * E * (f * b) + num 4))) := by
  intro v_off S J V_coeff lift
  have hm := le_trans hr mesh
  have hsize : Γ ⊢[PRAAx] le S (f * b) := by
    have hsplit := eq_add_of_le huf
    have h1 := add_le_add_left (u * b) (mul_le_mul_left v_off hwb)
    exact le_congr (.eqRefl _) (((congrMul hsplit (.eqRefl b)).eqTrans (add_mul _ _ _)).eqSymm) h1
  have hcnt : Γ ⊢[PRAAx] le f (f * b) :=
    le_congr (Common.mul_one_right f) (.eqRefl _) (mul_le_mul_left f hb1)
  have hdir := under_direct_jet_sample b w u f I D p_lvl E V M_jet L cp cn P_pi Q_pi
    piNum_i piDen_i hm hi hD hp hP_pi hQ_pi hpi_num hpi_den hpi_cross huf hwb fb fi fd fp fP fQ paid
  exact sampledLiftOrder_gram_upper
    (directJetDenominator b w u f E I D piDen_i)
    (directJetNumerator E S piNum_i) M_jet L E S f J cp cn k P m v G Q R r_prec b c
    he hg hR hr rank mesh hsize hcnt center hdir

-- ============================================================================
-- Section 3: Frame-column monotonicity (generalizing `OrdinaryQueryFrameLower`)
-- ============================================================================

/-- Twenty-unit source allowance matching `TerminalRateProjectionAllowance.sourceAllowance`. -/
def sourceAllowance20 (f a A : PTm n) : PTm n :=
  num 20 * f * a * A

theorem frame_column_monotone (K E R_short Z_diag f a A F O_branch Y : PTm n)
    (lower_diag : Γ ⊢[PRAAx] le R_short Z_diag)
    (logs : Γ ⊢[PRAAx] le (num 16 * F) A) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat (R_short + E * (num 16 * f * a * F)) - ZT.ofNat Y))
      (ZT.ofNat K * (ZT.ofNat (Z_diag + E * (O_branch + sourceAllowance20 f a A)) - ZT.ofNat Y)) := by
  ipra_zle [sourceAllowance20]
    𝔞 K * sl lower_diag + 𝔞 (K * E * O_branch) + 𝔞 (K * E * f * a) * sl logs +
      𝔞 (num 19 * K * E * f * a * A)

theorem frame_lower_of_diagram_column_aux
    {P v r E F K Z m c H k J f a l Z_diag O_branch A : PTm n} {N_col β : ZT n}
    (hP : Γ ⊢[PRAAx] le one P) (hr1 : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hEF : Γ ⊢[PRAAx] le one (E * F)) (pad : Γ ⊢[PRAAx] le (num 3) Z)
    (lower_diag : Γ ⊢[PRAAx] le (m * (c * H + k * J)) Z_diag)
    (logs : Γ ⊢[PRAAx] le (num 16 * F) A)
    (col_paid : Γ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat (Z_diag + E * (O_branch + sourceAllowance20 f a A)) -
        ZT.ofNat (E * a * c * l))) N_col)
    (aux_paid : Γ ⊢[PRAAx] zle (ZT.ofNat (K * m * k * J)) (ZT.ofNat (E * F) * β)) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * F)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * F) * (signedBlockPrice P v r (E * F) Z N_col β - ZT.ofNat one)) := by
  have hcol := frame_column_monotone K E (m * (c * H + k * J)) Z_diag f a A F O_branch
    (E * a * c * l) lower_diag logs
  exact frame_lower_of_signedBlockPrice_aux hP hr1 hrv hEF pad
    (by ipra_zle zsl hcol + zsl col_paid) aux_paid

theorem frame_lower_of_diagram_column_balanced
    {P v r E F K Z m c H k J f a l Z_diag O_branch A : PTm n} {N_col β : ZT n}
    (hP : Γ ⊢[PRAAx] le one P) (hr1 : Γ ⊢[PRAAx] le one r) (hvr : Γ ⊢[PRAAx] v ≐ r)
    (hEF : Γ ⊢[PRAAx] le one (E * F)) (pad : Γ ⊢[PRAAx] le (num 3) Z)
    (lower_diag : Γ ⊢[PRAAx] le (m * (c * H + k * J)) Z_diag)
    (logs : Γ ⊢[PRAAx] le (num 16 * F) A)
    (col_paid : Γ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat (Z_diag + E * (O_branch + sourceAllowance20 f a A)) -
        ZT.ofNat (E * a * c * l))) N_col) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * F)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * F) * (signedBlockPrice P v r (E * F) Z N_col β - ZT.ofNat one)) := by
  have hcol := frame_column_monotone K E (m * (c * H + k * J)) Z_diag f a A F O_branch
    (E * a * c * l) lower_diag logs
  exact frame_lower_of_signedBlockPrice_balanced hP hr1 hvr hEF pad
    (by ipra_zle zsl hcol + zsl col_paid)

#print axioms under_diagram_product
#print axioms directJetDenominator_pos
#print axioms directJetNumerator_pos
#print axioms under_direct_jet_sample
#print axioms direct_sampledLiftOrder_gram_upper
#print axioms frame_column_monotone
#print axioms frame_lower_of_diagram_column_aux
#print axioms frame_lower_of_diagram_column_balanced

end LeanProofs.IPRA.Analysis.DirectJetAndFrameColumnBounds
