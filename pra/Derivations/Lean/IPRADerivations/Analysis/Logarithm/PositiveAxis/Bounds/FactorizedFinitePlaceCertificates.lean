import IPRADerivations.Foundations.FactorizedValuationBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RowCoefficientNormsAndFullRank

/-! # Factorized, `r`-independent finite-place certificates for `D`, `G`, and `Z`

Zero-`GRH` module at arbitrary arity `n` decoupling the combined finite-place
check `finiteNetChecks` on `H r = D · G^u · Z` into three independent,
`r`-independent factor checks:
1. `gramNetChecks` on `D = element F m P Q h k d` (modulus + Gram tables `P, Q`,
   denominator `total`).
2. `scalarFactorChecks` on `G` (denominator `scalarDenom F G m`).
3. `scalarFactorChecks` on `Z` (denominator `scalarDenom F Z m`).

Structured into two namespaces matching Waves 25–33:
1. `LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (4 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (correctedGain_active embeddingAmount embeddingBlend embeddingBlend_at
   embeddingBlend_fees_at_prime embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators
  (clean outside positive split subst_total subst_vector total vector vector_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicGram
  (element neutral subst_element)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct (valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm subst_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialGram (gram)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero subst_nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready shaped subst_rows)
open _root_.LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds
  (correctedElement subst_correctedElement)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedBounds signedCap)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid
  (scalarAt subst_scalarAt)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable
  (padding subst_table table)
open _root_.LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open _root_.LeanProofs.IPRA.Foundations.FactorizedValuationBudgets
  (blended_valuation_net blended_valuation_zero pair_pos)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open _root_.LeanProofs.IPRA.Foundations.ReserveClockAndExceptionBounds
  (lt_add_succ_of_le lt_add_succ_of_lt nonneg_zero_zt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Combined literal denominator product for the modulus `F` and a scalar factor `G`. -/
def scalarDenom (F G m : PTm n) : PTm n :=
  vector F m * vector G m

ipra_subst scalarDenom [subst_vector]

def gramException (p F m P Q h k d : PTm n) (e : ZT n) : Fm PTm n :=
  dvd p (total F m P Q h k d) ⋎ lt e.pos e.neg

def gramProbe (p F m P Q h k d S v : PTm n) (e : ZT n) : Fm PTm n :=
  gramException p F m P Q h k d e ⟶
    (_root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.test
      p F (element F m P Q h k d) m S e ⋎
     _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.test
      p F (element F m P Q h k d) m S v e)

def gramNetExponent (a E_I : ZB) (c : PTm 1) (p x : PTm n) : ZT n :=
  ZT.ofNat two * E_I.val p x - ZT.ofNat (scalarAt c x) * a.val p x

def gramNetRow (a E_I : ZB) (c : PTm 1) (p F m P Q h k d S v N x : PTm n) : Fm PTm n :=
  (lt p N ⟶ gramProbe p F m P Q h k d S v (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ gramProbe p F m P Q h k d S v (ZT.ofNat zero))

def gramNetChecks (a E_I : ZB) (c : PTm 1) (V_D : PTm 2)
    (F m P Q h k d S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶
    prime (var 0) ⟶
    gramNetRow a E_I c (var 0) (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
      (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift S)
      (inst2 V_D (var 0) (Syn.shift x)) (Syn.shift N) (Syn.shift x))

def scalarException (p F G m : PTm n) (e : ZT n) : Fm PTm n :=
  dvd p (scalarDenom F G m) ⋎ lt e.pos e.neg

def scalarProbe (p F G m S v : PTm n) (e : ZT n) : Fm PTm n :=
  scalarException p F G m e ⟶
    (_root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.test
      p F (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m S e ⋎
     _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.test
      p F (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m S v e)

def scalarFactorRow (E_X : ZB) (p F G m S v N x : PTm n) : Fm PTm n :=
  (lt p N ⟶ scalarProbe p F G m S v (E_X.val p x)) ⋏
  (le N p ⟶ scalarProbe p F G m S v (ZT.ofNat zero))

def scalarFactorChecks (E_X : ZB) (V_X : PTm 2) (F G m S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (scalarDenom (Syn.shift F) (Syn.shift G) (Syn.shift m))) ⟶
    prime (var 0) ⟶
    scalarFactorRow E_X (var 0) (Syn.shift F) (Syn.shift G) (Syn.shift m)
      (Syn.shift S) (inst2 V_X (var 0) (Syn.shift x)) (Syn.shift N) (Syn.shift x))

/-- Positivity of `scalarDenom F G m`. -/
theorem scalarDenom_pos (F G m : PTm n) :
    Γ ⊢[PRAAx] le one (scalarDenom F G m) :=
  pair_pos _ _ (vector_positive F m) (vector_positive G m)

/-- Every prime dividing `scalarDenom F G m` is bounded above by `scalarDenom F G m`. -/
theorem scalarDenom_divisor (p F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] dvd p (scalarDenom F G m)) :
    Γ ⊢[PRAAx] le p (scalarDenom F G m) := by
  have pos := scalarDenom_pos (Γ := Γ) F G m
  ipra_cases (zero_or_succ (scalarDenom F G m)) as [hz, hs] with [hp, hd, pos]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) hz pos)
  · exact dvd_le' (prime_eq_succ_pred hp) hd hs

/-- Every prime dividing `total F m P Q h k d` is bounded above by `total F m P Q h k d`. -/
theorem total_divisor (p F m P Q h k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] dvd p (total F m P Q h k d)) :
    Γ ⊢[PRAAx] le p (total F m P Q h k d) := by
  have pos := positive (Γ := Γ) F m P Q h k d
  ipra_cases (zero_or_succ (total F m P Q h k d)) as [hz, hs] with [hp, hd, pos]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) hz pos)
  · exact dvd_le' (prime_eq_succ_pred hp) hd hs

/-- Outside `scalarDenom`, both `F` and the scalar row table for `G` are `p`-integral. -/
theorem neutral_scalar (p F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (good : Γ ⊢[PRAAx] neg (dvd p (scalarDenom F G m))) :
    Γ ⊢[PRAAx] coefficients p F m ⋏
      _root_.LeanProofs.IPRA.Analysis.RationalIntegralCompanion.rows
        p (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m := by
  have pair := split p (vector F m) (vector G m) hp good
  have hFc := clean p F m hp pair.andE₁
  have hGc := clean p G m hp pair.andE₂
  exact .andI hFc (_root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.field p G m hGc)

/-- Outside `total` and for nonnegative `e`, `gramProbe` holds automatically. -/
theorem gramProbe_automatic (p F m P Q h k d S v : PTm n) (e : ZT n)
    (good : Γ ⊢[PRAAx] neg (dvd p (total F m P Q h k d)))
    (nonneg : Γ ⊢[PRAAx] le e.neg e.pos) :
    Γ ⊢[PRAAx] gramProbe p F m P Q h k d S v e := by
  refine .impI ?_
  ipra_cases Prf.hyp0 as [hd, hn] with [good.wk, nonneg.wk]
  · exact .botE _ (good.wk.impE hd)
  · exact le_lt_absurd _ nonneg.wk hn

/-- Outside `scalarDenom` and for nonnegative `e`, `scalarProbe` holds automatically. -/
theorem scalarProbe_automatic (p F G m S v : PTm n) (e : ZT n)
    (good : Γ ⊢[PRAAx] neg (dvd p (scalarDenom F G m)))
    (nonneg : Γ ⊢[PRAAx] le e.neg e.pos) :
    Γ ⊢[PRAAx] scalarProbe p F G m S v e := by
  refine .impI ?_
  ipra_cases Prf.hyp0 as [hd, hn] with [good.wk, nonneg.wk]
  · exact .botE _ (good.wk.impE hd)
  · exact le_lt_absurd _ nonneg.wk hn

/-- Soundness of `gramProbe` for the signed prime exponent of `norm (rows F m) (element ...) m`. -/
theorem gramProbe_bound (p F m P Q h k d S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))
    (tests : Γ ⊢[PRAAx] gramProbe p F m P Q h k d S v e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))) (ZT.ofNat m * e) := by
  have hshape := (ready (Γ := Γ) F m (gram P Q d h k) k (d + d) hm).andE₂.andE₂
  ipra_by_cases bad : gramException p F m P Q h k d e with *
  · ipra_cases (tests.impE bad) as [basic, raised] with [hp, hm, hn, hshape]
    · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
        p F (element F m P Q h k d) m S e hp hm hshape hn basic
    · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.bound
        p F (element F m P Q h k d) m S v e hp hm hshape hn raised
  · have good : (neg (gramException p F m P Q h k d e) :: Γ) ⊢[PRAAx]
        neg (dvd p (total F m P Q h k d)) :=
      .impI (bad.wk.impE (.orI₁ Prf.hyp0))
    have nonneg : (neg (gramException p F m P Q h k d e) :: Γ) ⊢[PRAAx]
        le e.neg e.pos :=
      (lt_or_le e.pos e.neg).orE (.botE _ (bad.wk.impE (.orI₂ Prf.hyp0))) Prf.hyp0
    have inp := outside p F m P Q h k d hp good
    have neut := neutral p F m P Q h k d hp hm inp.andE₁ inp.andE₂.andE₁ inp.andE₂.andE₂
    exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
      p F (element F m P Q h k d) m S e hp hm hshape hn
      (.andI inp.andE₁ (.orI₁ (.andI nonneg neut)))

/-- Soundness of `scalarProbe` for the signed prime exponent of `norm (rows F m) (rows G m) m`. -/
theorem scalarProbe_bound (p F G m S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m))
    (tests : Γ ⊢[PRAAx] scalarProbe p F G m S v e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m))) (ZT.ofNat m * e) := by
  have hshape := shaped (Γ := Γ) G m
  ipra_by_cases bad : scalarException p F G m e with *
  · ipra_cases (tests.impE bad) as [basic, raised] with [hp, hm, hn, hshape]
    · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
        p F (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m S e hp hm hshape hn basic
    · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.bound
        p F (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m S v e hp hm hshape hn raised
  · have good : (neg (scalarException p F G m e) :: Γ) ⊢[PRAAx]
        neg (dvd p (scalarDenom F G m)) :=
      .impI (bad.wk.impE (.orI₁ Prf.hyp0))
    have nonneg : (neg (scalarException p F G m e) :: Γ) ⊢[PRAAx]
        le e.neg e.pos :=
      (lt_or_le e.pos e.neg).orE (.botE _ (bad.wk.impE (.orI₂ Prf.hyp0))) Prf.hyp0
    have neut := neutral_scalar p F G m hp good
    exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
      p F (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m S e hp hm hshape hn
      (.andI neut.andE₁ (.orI₁ (.andI nonneg neut.andE₂)))

/-- Pointwise Gram-factor valuation bound inside and outside the source cutoff `N`. -/
theorem gramNet_at_prime (a E_I : ZB) (c : PTm 1)
    (p F m P Q h k d S v N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))
    (tests : Γ ⊢[PRAAx]
      lt p (N + succ (total F m P Q h k d)) ⟶ prime p ⟶
        gramNetRow a E_I c p F m P Q h k d S v N x) :
    Γ ⊢[PRAAx]
      (lt p N ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (element F m P Q h k d) m))) (ZT.ofNat m * gramNetExponent a E_I c p x)) ⋏
      (le N p ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (element F m P Q h k d) m))) (ZT.ofNat m * ZT.ofNat zero)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have hlt := lt_add_succ_of_lt (Γ := lt p N :: Γ) p N (total F m P Q h k d) Prf.hyp0
    have probe := ((tests.wk.impE hlt).impE hp.wk).andE₁.impE Prf.hyp0
    exact gramProbe_bound p F m P Q h k d S v (gramNetExponent a E_I c p x) hp.wk hm.wk hn.wk probe
  · have probe : (le N p :: Γ) ⊢[PRAAx]
        gramProbe p F m P Q h k d S v (ZT.ofNat zero) := by
      ipra_by_cases hd : dvd p (total F m P Q h k d) with *
      · have hle := total_divisor p F m P Q h k d hp hd
        have hlt := lt_add_succ_of_le p N (total F m P Q h k d) hle
        exact ((tests.impE hlt).impE hp).andE₂.impE Prf.hyp0.wk
      · exact gramProbe_automatic p F m P Q h k d S v (ZT.ofNat zero) hd nonneg_zero_zt
    exact gramProbe_bound p F m P Q h k d S v (ZT.ofNat zero) hp.wk hm.wk hn.wk probe

/-- Pointwise scalar-factor valuation bound inside and outside the source cutoff `N`. -/
theorem scalarFactor_at_prime (E_X : ZB) (p F G m S v N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m))
    (tests : Γ ⊢[PRAAx]
      lt p (N + succ (scalarDenom F G m)) ⟶ prime p ⟶
        scalarFactorRow E_X p F G m S v N x) :
    Γ ⊢[PRAAx]
      (lt p N ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m))) (ZT.ofNat m * E_X.val p x)) ⋏
      (le N p ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m))) (ZT.ofNat m * ZT.ofNat zero)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have hlt := lt_add_succ_of_lt (Γ := lt p N :: Γ) p N (scalarDenom F G m) Prf.hyp0
    have probe := ((tests.wk.impE hlt).impE hp.wk).andE₁.impE Prf.hyp0
    exact scalarProbe_bound p F G m S v (E_X.val p x) hp.wk hm.wk hn.wk probe
  · have probe : (le N p :: Γ) ⊢[PRAAx]
        scalarProbe p F G m S v (ZT.ofNat zero) := by
      ipra_by_cases hd : dvd p (scalarDenom F G m) with *
      · have hle := scalarDenom_divisor p F G m hp hd
        have hlt := lt_add_succ_of_le p N (scalarDenom F G m) hle
        exact ((tests.impE hlt).impE hp).andE₂.impE Prf.hyp0.wk
      · exact scalarProbe_automatic p F G m S v (ZT.ofNat zero) hd nonneg_zero_zt
    exact scalarProbe_bound p F G m S v (ZT.ofNat zero) hp.wk hm.wk hn.wk probe

/-- Combine three independent factor finite-place checks into `signedBounds` for `D · G^u · Z`. -/
theorem blendedFactors_signedBounds (a I_zb G_zb Z_zb : ZB)
    (u_1 m_1 c_1 : PTm 1) (w V_D V_G V_Z : PTm 2)
    (F m P Q h k d G Z S N C x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one m)
    (hD_nz : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))
    (hG_nz : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows G m) m))
    (hZ_nz : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows Z m) m))
    (hD_chk : Γ ⊢[PRAAx] gramNetChecks a (fees I_zb w m_1) c_1 V_D F m P Q h k d S N x)
    (hG_chk : Γ ⊢[PRAAx] scalarFactorChecks (fees G_zb w m_1) V_G F G m S N x)
    (hZ_chk : Γ ⊢[PRAAx] scalarFactorChecks (fees Z_zb w m_1) V_Z F Z m S N x) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u_1)) w m_1
    Γ ⊢[PRAAx] signedBounds (table (net a E_blend c_1) N C x) C
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (correctedElement F m P Q h k d G Z (scalarAt u_1 x)) m) S m := by
  intro E_blend
  unfold signedBounds
  ipra_enter [hi, hp] with [hN, hm, hD_nz, hG_nz, hZ_nz]
    using [subst_nonzero, subst_norm, subst_rows, subst_correctedElement, subst_element,
      subst_table, subst_scalarAt]
  let p := (var 0 : PTm (n + 1))
  let x' := Syn.shift x
  let N' := Syn.shift N
  let C' := Syn.shift C
  let m' := Syn.shift m
  let S' := Syn.shift S
  let u' := scalarAt u_1 x'
  have bD := gramNet_at_prime a (fees I_zb w m_1) c_1 p _ _ _ _ _ _ _ _ _ _ _
    hp hm hD_nz hD_chk.allOpen.wk.wk
  have bG := scalarFactor_at_prime (fees G_zb w m_1) p _ _ _ _ _ _ _
    hp hm hG_nz hG_chk.allOpen.wk.wk
  have bZ := scalarFactor_at_prime (fees Z_zb w m_1) p _ _ _ _ _ _ _
    hp hm hZ_nz hZ_chk.allOpen.wk.wk
  have val := valuation p
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (Syn.shift F) m')
    (element (Syn.shift F) m' (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (Syn.shift G) m')
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (Syn.shift Z) m')
    m' u' hp hm (sequence_length _ _ _) (shaped _ _)
    (ready _ _ (gram _ _ _ _ _) _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)
    hD_nz hG_nz hZ_nz
  ipra_cases (lt_or_le p N') as [early, late] with [hi, hN, bD, bG, bZ, val]
  · have comb := blended_valuation_net S' m' u' _ _ _
      ((fees I_zb w m_1).val p x') ((fees G_zb w m_1).val p x')
      ((fees Z_zb w m_1).val p x') (ZT.ofNat (scalarAt c_1 x') * a.val p x')
      (bD.andE₁.impE early) (bG.andE₁.impE early) (bZ.andE₁.impE early)
    have hact := correctedGain_active a E_blend c_1 p N' C' x' early hN
    have hfee := embeddingBlend_fees_at_prime
      (Γ := lt p N' :: prime (var 0) :: lt (var 0) (subst (fun i => var i.succ) C) :: Γ.map Fm.shift)
      I_zb G_zb Z_zb u_1 m_1 w p x'
    have hbl := embeddingBlend_at
      (Γ := lt p N' :: prime (var 0) :: lt (var 0) (subst (fun i => var i.succ) C) :: Γ.map Fm.shift)
      (fees I_zb w m_1) (fees G_zb w m_1) (fees Z_zb w m_1) u_1 p x'
    refine zle_congr ?_ ?_ comb
    · simp only [ZT.toZ_neg, ZT.toZ_mul]
      exact congrArg (fun t => -(ZT.toZ _ (ZT.ofNat S') * t)) (ZT.toZ_eq val.andE₂).symm
    · have eq1 := ZT.toZ_eq hact
      have eq2 := ZT.toZ_eq hfee
      have eq3 := ZT.toZ_eq hbl
      simp only [embeddingAmount, ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eq1 eq2 eq3 ⊢
      change _ = Groth.ι (IPRA.Q.mk _ m') * ZT.toZ _ (signedCap (table (net a E_blend c_1) N' C' x') p)
      rw [eq1]
      dsimp only [E_blend, u']
      rw [eq2, eq3]
  · have comb := blended_valuation_zero S' m' u' _ _ _
      (bD.andE₂.impE late) (bG.andE₂.impE late) (bZ.andE₂.impE late)
    have pad := padding (net a E_blend c_1) N' C' p x' hi late
    have zeroCap : (le N' p :: prime (var 0) :: lt (var 0) (subst (fun i => var i.succ) C) :: Γ.map Fm.shift) ⊢[PRAAx]
        ZT.eq (signedCap (table (net a E_blend c_1) N' C' x') p) (ZT.ofNat zero) := by
      apply ZT.derive
      unfold ZT.toZ
      rw [natEq pad.andE₁, natEq pad.andE₂]
      rfl
    refine zle_congr ?_ ?_ comb
    · simp only [ZT.toZ_neg, ZT.toZ_mul]
      exact congrArg (fun t => -(ZT.toZ _ (ZT.ofNat S') * t)) (ZT.toZ_eq val.andE₂).symm
    · rw [ZT.toZ_mul, ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq zeroCap).symm

#print axioms scalarDenom_pos
#print axioms scalarDenom_divisor
#print axioms total_divisor
#print axioms neutral_scalar
#print axioms gramProbe_automatic
#print axioms scalarProbe_automatic
#print axioms gramProbe_bound
#print axioms scalarProbe_bound
#print axioms gramNet_at_prime
#print axioms scalarFactor_at_prime
#print axioms blendedFactors_signedBounds

end LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates

-- ============================================================================
-- Section 2: `r`-independent factorized certificates on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (blendedFactors_signedBounds)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank (rowFullRank_nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrice (at_variable)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `r`-independent finite-place certificate for the Gram determinant factor `a.D`. -/
def gramNetChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (V_D : PTm 2) (S N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates.gramNetChecks
    a_zb E_I c V_D a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree S N x

/-- `r`-independent finite-place certificate for a scalar factor (`a.gamma` or `a.volume`). -/
def scalarFactorChecks (a : CorrectedGramData n) (G_list : PTm n) (E_X : ZB)
    (V_X : PTm 2) (S N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates.scalarFactorChecks
    E_X V_X a.modulus G_list a.degree S N x

/-- Deduce `signedBounds` for `a.q r` from three `r`-independent factor checks and factor nonvanishing. -/
theorem blendedFactors_signedBounds_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (r S N C : PTm 1) (V_D V_G V_Z : PTm 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hD_nz : Δ ⊢[PRAAx] nonzero (norm a.F a.D a.degree))
    (hG_nz : Δ ⊢[PRAAx] nonzero (norm a.F a.G a.degree))
    (hZ_nz : Δ ⊢[PRAAx] nonzero (norm a.F a.Z a.degree))
    (hD_chk : Δ ⊢[PRAAx] a.gramNetChecks a_zb (fees I_zb one a.degree) S V_D S N (var 0))
    (hG_chk : Δ ⊢[PRAAx] a.scalarFactorChecks a.gamma (fees G_zb one a.degree) V_G S N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] a.scalarFactorChecks a.volume (fees Z_zb one a.degree) V_Z S N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    Δ ⊢[PRAAx] signedBounds (table (net a_zb E_blend S) N C (var 0)) C (a.q r) S a.degree := by
  have h := blendedFactors_signedBounds a_zb I_zb G_zb Z_zb
    (a.auxiliary r) a.degree S one V_D V_G V_Z
    a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree
    a.gamma a.volume S N C (var 0)
    hN hm hD_nz hG_nz hZ_nz hD_chk hG_chk hZ_chk
  rw [at_variable] at h
  exact h

/-- Deduce `signedBounds` for `a.q r` from three `r`-independent factor full ranks and checks. -/
theorem blendedFactors_signedBounds_of_fullRanks {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (r S N C : PTm 1) (V_D V_G V_Z : PTm 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hG_rk : Δ ⊢[PRAAx] a.fullRankOf a.G)
    (hZ_rk : Δ ⊢[PRAAx] a.fullRankOf a.Z)
    (hD_chk : Δ ⊢[PRAAx] a.gramNetChecks a_zb (fees I_zb one a.degree) S V_D S N (var 0))
    (hG_chk : Δ ⊢[PRAAx] a.scalarFactorChecks a.gamma (fees G_zb one a.degree) V_G S N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] a.scalarFactorChecks a.volume (fees Z_zb one a.degree) V_Z S N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    Δ ⊢[PRAAx] signedBounds (table (net a_zb E_blend S) N C (var 0)) C (a.q r) S a.degree :=
  a.blendedFactors_signedBounds_at a_zb I_zb G_zb Z_zb r S N C V_D V_G V_Z hN hm
    (rowFullRank_nonzero a.F a.D a.degree hD_rk)
    (rowFullRank_nonzero a.F a.G a.degree hG_rk)
    (rowFullRank_nonzero a.F a.Z a.degree hZ_rk)
    hD_chk hG_chk hZ_chk

/-- Logarithmic bound on `a.q r` using only `r`-independent factor full ranks and power caps. -/
theorem log_of_strict_powerCaps_and_factorRanks (a : CorrectedGramData n) (r P D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem s_G s_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hg_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (_root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates b D (a.auxiliary r)))
    (hG_pow : Γ ⊢[PRAAx] a.rowPowerCap a.G one one s_G)
    (hZ_pow : Γ ⊢[PRAAx] a.rowPowerCap a.Z one one s_Z)
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (hG_rk : Γ ⊢[PRAAx] a.fullRankOf a.G)
    (hZ_rk : Γ ⊢[PRAAx] a.fullRankOf a.Z) :
    Γ ⊢[PRAAx] logBound (a.q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.log_of_norms r P D b hm hD
    (a.q_nonzero_of_factor_fullRanks r hm hD_rk hG_rk hZ_rk)
    (a.norms_of_strict_and_powerCaps r D b W A_col B_col C_col D_col s_rem s_G s_Z
      hm hh hr hD hg_nonneg hv_nonneg sep tests hG_pow hZ_pow)

/-- Joint `nonzero (a.q r)` and `signedBounds` from `r`-independent factor full ranks and checks. -/
theorem gramNet_and_scalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (r S N C : PTm 1) (V_D V_G V_Z : PTm 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hG_rk : Δ ⊢[PRAAx] a.fullRankOf a.G)
    (hZ_rk : Δ ⊢[PRAAx] a.fullRankOf a.Z)
    (hD_chk : Δ ⊢[PRAAx] a.gramNetChecks a_zb (fees I_zb one a.degree) S V_D S N (var 0))
    (hG_chk : Δ ⊢[PRAAx] a.scalarFactorChecks a.gamma (fees G_zb one a.degree) V_G S N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] a.scalarFactorChecks a.volume (fees Z_zb one a.degree) V_Z S N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    Δ ⊢[PRAAx] nonzero (a.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (a.q r) S a.degree :=
  .andI (a.q_nonzero_of_factor_fullRanks r hm hD_rk hG_rk hZ_rk)
    (a.blendedFactors_signedBounds_of_fullRanks a_zb I_zb G_zb Z_zb r S N C V_D V_G V_Z
      hN hm hD_rk hG_rk hZ_rk hD_chk hG_chk hZ_chk)

#print axioms blendedFactors_signedBounds_at
#print axioms blendedFactors_signedBounds_of_fullRanks
#print axioms log_of_strict_powerCaps_and_factorRanks
#print axioms gramNet_and_scalars_settled_at

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
