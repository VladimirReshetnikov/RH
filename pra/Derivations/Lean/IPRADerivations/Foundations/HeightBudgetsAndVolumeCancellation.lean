import IPRADerivations.Foundations.SignedPriceAccounting
import IPRADerivations.Foundations.SignedVolumeAndCompletionBudgets

/-! # Height budgets, volume cancellation, and mesh-price credit ledgers

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) extracting and generalizing to arbitrary arity `n`:
1. `HeightBudget` splitting (`TerminalLocalHeight.Budget`).
2. Ceiling refinement scaling and padded archimedean price (`TerminalRateBudget`).
3. Signed `completionHeightDifference` (`TerminalCompletionNormHeight`),
   joint volume cancellation (`TerminalRateVolumeCancellation`), and diagram
   surplus (`TerminalRateDiagramSurplus`).
4. Mesh-price credit reductions (`TerminalRateArchCredit`,
   `TerminalRateDirectionCredit`, `TerminalRateChainCredit`) and cubic volume
   fee settlement (`TerminalRateVolumeFees`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation

open_ipra
open LeanProofs.IPRA.Foundations.SignedPriceAccounting (zlt zle_cancel_pos_left)
open LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets (completionCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zt_halves (a b : PTm n) :
    ZT.toZ Γ ⟨a, b⟩ = Groth.ι (Q.mk Γ a) - Groth.ι (Q.mk Γ b) := rfl

private theorem zlt_zero_of_one_le {w : PTm n} (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] zlt (ZT.ofNat zero) (ZT.ofNat w) := by
  unfold zlt
  ipra_zle sl hw

-- ============================================================================
-- Section 1: Height budgets and splitting
-- ============================================================================

/-- Combined archimedean and finite height charges for a determinant comparison. -/
structure HeightBudget (n : ℕ) where
  covolume : ZT n
  short : ZT n
  gammaArch : ZT n
  volumeArch : ZT n
  index : ZT n
  gammaFinite : ZT n
  volumeFinite : ZT n
  gamma : ZT n
  volume : ZT n

namespace HeightBudget

def finiteAmount (u : PTm n) (i g z : ZT n) : ZT n :=
  ZT.ofNat two * i + ZT.ofNat u * g + z

variable (b : HeightBudget n)

def arch (u : PTm n) : ZT n :=
  b.covolume + ZT.ofNat u * (b.short + b.gammaArch) + b.volumeArch

def finite (u : PTm n) : ZT n :=
  finiteAmount u b.index b.gammaFinite b.volumeFinite

def total (u : PTm n) : ZT n :=
  b.covolume + ZT.ofNat two * b.index + ZT.ofNat u * (b.short + b.gamma) + b.volume

def fits : Fm PTm n :=
  zle (b.gammaArch + b.gammaFinite) b.gamma ⋏ zle (b.volumeArch + b.volumeFinite) b.volume

def padded : HeightBudget n :=
  { b with covolume := b.covolume + ZT.ofNat one }

def combined (u : PTm n) : ZT n :=
  b.covolume + b.volume + ZT.ofNat u * (b.short + b.gamma)

theorem split (u : PTm n) (h : Γ ⊢[PRAAx] b.fits) :
    Γ ⊢[PRAAx] zle (b.arch u + b.finite u) (b.total u) := by
  unfold arch finite finiteAmount total
  ipra_zle 𝔞 u * zsl h.andE₁ + zsl h.andE₂

end HeightBudget

-- ============================================================================
-- Section 2: Rate totals, ceiling refinement scaling, and padded price
-- ============================================================================

def rateTotal (u : PTm n) (a b g v : ZT n) : ZT n :=
  a + ZT.ofNat u * b + ZT.ofNat u * g + v

def refinement (u : PTm n) : PTm n := num 6 * succ u

def budgetScale (D u : PTm n) : PTm n := D * refinement u

def rawTarget (u : PTm n) (a : ZT n) : ZT n := ZT.ofNat (refinement u) * a

def raisedTarget (a : ZT n) : ZT n := a + ZT.ofNat two

def targetAt (u : PTm n) (a : ZT n) : ZT n := raisedTarget (rawTarget u a)

def targetCharge (u : PTm n) (a : ZT n) : ZT n := targetAt u a + ZT.ofNat one

theorem budgetScale_pos (D u : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (budgetScale D u) :=
  Common.one_le_mul _ _ hD (Common.one_le_mul _ _ (Common.one_le_succ (num 5)) (Common.one_le_succ u))

theorem padded_arch_price_eq (b : HeightBudget n) (D u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (rateTotal u (targetCharge u b.covolume) (targetCharge u b.short)
        (targetCharge u b.gammaArch) (targetCharge u b.volumeArch) * ZT.ofNat D)
      (b.padded.arch u * ZT.ofNat (budgetScale D u)) := by
  apply ZT.derive
  simp only [rateTotal, targetCharge, targetAt, raisedTarget, rawTarget, HeightBudget.padded,
    HeightBudget.arch, budgetScale, refinement, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat]
  ipra_simps
  ring

-- ============================================================================
-- Section 3: Signed completion height difference, volume cancellation, surplus
-- ============================================================================

def completionHeightDifference (N level levelNumerator r v H loss vp vm gp gm idx : PTm n) : ZT n :=
  ⟨vp + two * idx + completionCost N level levelNumerator r v + v * (levelNumerator + loss) + two * r * gm,
   v * H + two * r * gp + vm⟩

/-- Compare the combined price with the sum of the three allowances at denominator `S * E * F`. -/
def jointVolumePrice (b : HeightBudget n) (u S E F : PTm n) (cov : ZT n) (debit volume aux : PTm n) : Fm PTm n :=
  zle (ZT.ofNat (S * E * F) * b.combined u + ZT.ofNat debit)
    (ZT.ofNat S * cov + ZT.ofNat volume + ZT.ofNat (S * E * F * aux))

theorem jointVolumePrice_of_separate
    {b : HeightBudget n} {u S E F : PTm n} {cov : ZT n} {debit volume aux : PTm n}
    (short : Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * b.covolume) cov)
    (long : Γ ⊢[PRAAx] zle (ZT.ofNat (S * E * F) * b.volume + ZT.ofNat debit) (ZT.ofNat volume))
    (tail : Γ ⊢[PRAAx] zle (ZT.ofNat u * (b.short + b.gamma)) (ZT.ofNat aux)) :
    Γ ⊢[PRAAx] jointVolumePrice b u S E F cov debit volume aux := by
  unfold jointVolumePrice HeightBudget.combined
  ipra_zle 𝔞 S * zsl short + zsl long + 𝔞 (S * E * F) * zsl tail

def volumeCancellationTests
    (b : HeightBudget n) (u r v N base ℓ loss idx D E F S m a k c H J P Δ : PTm n) : Fm PTm n :=
  jointVolumePrice b u S E F
    (ZT.ofNat (D * r) * (ZT.ofNat (m * (c * H + k * J)) - ZT.ofNat (E * a * c * P)) +
      ZT.ofNat (E * F * (two * (r * ℓ))))
    (D * v * m * k * Δ) (S * E * F * v * (ℓ + loss)) (completionCost N base ℓ r v) ⋏
  zle b.index (ZT.ofNat idx)

def volumeComparison (cost t : ZT n) (r K D E F S m a k c H P U : PTm n) : Fm PTm n :=
  zle (ZT.ofNat (S * E * F) * (cost + ZT.ofNat (num 3) - t) + ZT.ofNat (S * E * F * (r * K)))
    (ZT.ofNat (D * r) * (ZT.ofNat (S * (m * c * H) + E * m * k * U) - ZT.ofNat (S * E * a * c * P)) +
      ZT.ofNat (S * E * F * num 4))

theorem cancel_volume_budget
    (b : HeightBudget n) (u r v N base ℓ loss idx D E F S m a k c H J P Δ U C K : PTm n)
    (rank : Γ ⊢[PRAAx] le r v)
    (gap : Γ ⊢[PRAAx] E * U + Δ ≐ S * J)
    (bounds : Γ ⊢[PRAAx] volumeCancellationTests b u r v N base ℓ loss idx D E F S m a k c H J P Δ) :
    let t := completionHeightDifference N base ℓ r v zero loss
      (two * (r * ℓ) + r * C * K) zero zero zero idx
    Γ ⊢[PRAAx] volumeComparison (b.padded.total u) t r (C * K) D E F S m a k c H P U := by
  intro t
  unfold volumeCancellationTests jointVolumePrice HeightBudget.combined at bounds
  let price := bounds.andE₁
  let index := bounds.andE₂
  unfold volumeComparison
  ipra_zle [t, completionHeightDifference, zt_halves, HeightBudget.padded, HeightBudget.total]
    zsl price + 𝔞 (S * E * F * two) * zsl index +
      𝔞 (D * m * k * Δ) * sl rank with 𝔞 (D * r * m * k) * natEq gap

def diagramSurplus (E R O J c m a d : PTm n) : PTm n :=
  monus (R + E * O) (J + two * c * m * a * d)

theorem diagram_surplus_exact_price (E R O J c m a d f A F : PTm n)
    (low : Γ ⊢[PRAAx] le J R)
    (cost : Γ ⊢[PRAAx] le (two * c * m * a * d) (E * O))
    (cap : Γ ⊢[PRAAx] le (F * F * (R + E * O)) (F * F * J + E * f * a * pw A (num 3))) :
    let e := diagramSurplus E R O J c m a d
    Γ ⊢[PRAAx] (J + two * c * m * a * d + e ≐ R + E * O) ⋏
      le (F * F * e) (E * f * a * pw A (num 3)) := by
  intro e
  have eq := eq_add_of_le (add_le_add₂ low cost)
  refine .andI eq.eqSymm ?_
  ipra_le! with [cap, congrMul (Prf.eqRefl (F * F)) eq] using [e, diagramSurplus]

-- ============================================================================
-- Section 4: Parameterized mesh-price checks, credit reductions, and cubic fees
-- ============================================================================

def meshPriceTarget (S_pow F E : PTm n) (v b : ZT n) : ZT n :=
  ZT.ofNat F * (ZT.ofNat S_pow * (v + ZT.ofNat one - b) + ZT.ofNat (one + E))

/-- Parameterized mesh-price inequality matching `TerminalSourceMeshPrice.check` when `S_pow = one`. -/
def meshPriceCheck (r D S_pow J F Z_den S_far m g_places a L_base round_term : PTm n)
    (v b g : ZT n) : Fm PTm n :=
  let factor := Z_den * num 9
  let scale := two * S_far * (Z_den * Z_den)
  let charge := Z_den * Z_den * m
  let rounding := scale * round_term
  let lossBound := (two * S_far) * g_places * a * (L_base * L_base * L_base) * F
  let ask := meshPriceTarget S_pow F one v b
  let net := ZT.ofNat charge * g - ZT.ofNat (J * rounding)
  zle (ZT.ofNat J * (ZT.ofNat factor * (ZT.ofNat scale * ask)))
    (ZT.ofNat (D * (two * r)) * (ZT.ofNat factor * net - ZT.ofNat (J * lossBound)))

theorem HeightBudget.balance_meshPriceCheck
    (b : HeightBudget n) (u r D S_pow J F Z_den S_far m g_places a L_base round_term : PTm n)
    (t g : ZT n) (fits : Γ ⊢[PRAAx] b.fits)
    (h : Γ ⊢[PRAAx] meshPriceCheck r D S_pow J F Z_den S_far m g_places a L_base round_term
      (b.total u) t g) :
    Γ ⊢[PRAAx] meshPriceCheck r D S_pow J F Z_den S_far m g_places a L_base round_term
      (b.arch u + b.finite u) t g := by
  have ha := b.split u fits
  dsimp only [meshPriceCheck, meshPriceTarget] at h ⊢
  ipra_zle zsl h + 𝔞 (J * (Z_den * num 9) * (two * S_far * (Z_den * Z_den)) * F * S_pow) * zsl ha

def archCreditWidth (F f E m a : PTm n) : PTm n :=
  two * (F * F) * f * E * m * a

def archCreditRows (F f E m a k c A P Y W R J O : PTm n) : ZT n :=
  ZT.ofNat (two * (F * F) * (f * R + f * E * O + E * m * c * a * W)) -
    ZT.ofNat (two * (F * F) * (f * m * k * J + f * E * m * c * a * Y + f * E * a * c * P) +
      two * (E * f) * (f * a * pw A (num 3)))

def archCredit (b V H h q u c X N d U w : PTm n) (z : ZT n) : ZT n :=
  let plain := ZT.ofNat (b * (V * H * (h * (u * X + c * q * N))) + d * U) -
    ZT.ofNat (b * (V * H * (h * (u * N))))
  ZT.ofNat w * plain + ZT.ofNat (b * V * H * h * q) * z

theorem archCredit_lower (F f E m a k c A P Y W R J O b V H h q u X N d U cp cn : PTm n)
    (price : Γ ⊢[PRAAx] le (two * (F * F) * (f * R + f * E * O + E * m * c * a * W + f * E * m * c * a * cn))
      (two * (F * F) * (f * m * k * J + f * E * m * c * a * (Y + cp) + f * E * a * c * P) +
        two * (E * f) * (f * a * pw A (num 3)))) :
    let w := archCreditWidth F f E m a
    let z := archCreditRows F f E m a k c A P Y W R J O
    let g := ZT.ofNat (b * (V * H * (h * (u * X + c * q * (N + cp)))) + d * U) -
      ZT.ofNat (b * (V * H * (h * (u * N + c * q * cn))))
    Γ ⊢[PRAAx] zle (archCredit b V H h q u c X N d U w z) (ZT.ofNat w * g) := by
  intro w z g
  dsimp only [archCredit, w, z, g, archCreditRows, archCreditWidth]
  ipra_zle 𝔞 (b * V * H * h * q) * sl price

theorem archCredit_apply_meshPriceCheck
    (r D S_pow F_lvl Z_den S_far m_lift g_places a L_base round_term d w : PTm n)
    (v t g g₀ : ZT n)
    (positive : Γ ⊢[PRAAx] le one w)
    (bound : Γ ⊢[PRAAx] zle g₀ (ZT.ofNat w * g))
    (paid : Γ ⊢[PRAAx] meshPriceCheck r D S_pow (w * d) F_lvl Z_den S_far m_lift g_places a L_base round_term v t g₀) :
    Γ ⊢[PRAAx] meshPriceCheck r D S_pow d F_lvl Z_den S_far m_lift g_places a L_base round_term v t g := by
  dsimp only [meshPriceCheck, meshPriceTarget] at paid ⊢
  apply zle_cancel_pos_left (zlt_zero_of_one_le positive)
  ipra_zle zsl paid + 𝔞 (D * (two * r) * (Z_den * num 9) * (Z_den * Z_den * m_lift)) * zsl bound

def directionDivisor (F E m q : PTm n) : PTm n := F * F * E * m * q

def directionCredit (F f E m a k c A P Y W R O q u X T S Δ : PTm n) : ZT n :=
  ZT.ofNat (F * F * (S * (E * m * a * (u * X + c * q * T) + q * (R + E * O + two * m * c * a * W)))) -
    ZT.ofNat (F * F * (S * (E * m * a * (u * T) + q * (E * m * c * a * Y + E * a * c * P)) + q * (m * k * Δ)) +
      S * q * (E * f * a * pw A (num 3)))

theorem directionCredit_compare (F f m x b k c A P Y W R J O V H N B S q u X T U Δ : PTm n)
    (gap : Γ ⊢[PRAAx] (two * f) * U + Δ ≐ S * J) :
    let E := two * f
    let a := x * b
    let d := V * (H * (q * (N * B)))
    let w := archCreditWidth F f E m a
    let old := archCredit b V H (x * B * (N * S)) q u c X T d (k * U) w
      (archCreditRows F f E m a k c A P Y W R J O)
    let net := directionCredit F f E m a k c A P Y W R O q u X T S Δ
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * f * a * V * H * N * B) * net) old := by
  intro E a d w old net
  dsimp only [E, a, d, w, old, net, directionCredit, archCredit, archCreditRows, archCreditWidth] at gap ⊢
  ipra_zle 0 with 𝔞 (two * f * (x * b) * V * H * N * B * (F * F * q * m * k)) * natEq gap

theorem directionCredit_apply_meshPriceCheck
    (r D S_pow F_lvl Z_den S_far m_lift g_places a_loss L_base round_term : PTm n)
    (F f m x b V H N B q : PTm n) (v t net old : ZT n)
    (lower : Γ ⊢[PRAAx] zle (ZT.ofNat (two * f * (x * b) * V * H * N * B) * net) old)
    (paid : Γ ⊢[PRAAx] meshPriceCheck r D S_pow (directionDivisor F (two * f) m q) F_lvl
      Z_den S_far m_lift g_places a_loss L_base round_term v t net) :
    Γ ⊢[PRAAx] meshPriceCheck r D S_pow (archCreditWidth F f (two * f) m (x * b) * (V * (H * (q * (N * B)))))
      F_lvl Z_den S_far m_lift g_places a_loss L_base round_term v t old := by
  dsimp only [meshPriceCheck, meshPriceTarget, archCreditWidth, directionDivisor] at paid lower ⊢
  ipra_zle 𝔞 (two * f * (x * b) * V * H * N * B) * zsl paid +
    𝔞 (D * (two * r) * (Z_den * num 9) * (Z_den * Z_den * m_lift)) * zsl lower

def chainDivisor (F E m : PTm n) : PTm n := F * F * E * m

def chainCredit (F f E m a k c A P S H U h : PTm n) : ZT n :=
  ZT.ofNat (F * F * (S * (m * c * H + h) + E * m * k * U)) -
    ZT.ofNat (F * F * S * E * a * c * P + S * E * f * a * pw A (num 3))

theorem chainCredit_reduced (F f m a k c A P Y W R O q u X T S Δ H U J d e h : PTm n)
    (count : Γ ⊢[PRAAx] f ≐ c * q)
    (mean : Γ ⊢[PRAAx] W + u * X + f * T + d ≐ f * Y + u * T)
    (rows : Γ ⊢[PRAAx] m * (c * H + k * J) + two * c * m * a * d + e ≐ R + (two * f) * O)
    (gap : Γ ⊢[PRAAx] (two * f) * U + Δ ≐ S * J)
    (reserve : Γ ⊢[PRAAx] le h e) :
    let E := two * f
    Γ ⊢[PRAAx] zle (ZT.ofNat q * chainCredit F f E m a k c A P S H U h)
      (directionCredit F f E m a k c A P Y W R O q u X T S Δ) := by
  intro E
  dsimp only [E, chainCredit, directionCredit] at rows gap ⊢
  ipra_zle 𝔞 (F * F * S * q) * sl reserve with
    𝔞 (F * F * S * two * m * a * c * q) * natEq mean +
    (𝔞 (F * F * S * two * m * a * u * X) - 𝔞 (F * F * S * two * m * a * u * T)) * natEq count -
    𝔞 (F * F * S * q) * natEq rows - 𝔞 (F * F * q * m * k) * natEq gap

theorem chainCredit_apply_meshPriceCheck
    (r D S_pow F_lvl Z_den S_far m_lift g_places a_loss L_base round_term : PTm n)
    (F E m q : PTm n) (v t net old : ZT n)
    (lower : Γ ⊢[PRAAx] zle (ZT.ofNat q * net) old)
    (paid : Γ ⊢[PRAAx] meshPriceCheck r D S_pow (chainDivisor F E m) F_lvl
      Z_den S_far m_lift g_places a_loss L_base round_term v t net) :
    Γ ⊢[PRAAx] meshPriceCheck r D S_pow (directionDivisor F E m q) F_lvl
      Z_den S_far m_lift g_places a_loss L_base round_term v t old := by
  dsimp only [meshPriceCheck, meshPriceTarget, chainDivisor, directionDivisor] at paid lower ⊢
  ipra_zle 𝔞 q * zsl paid + 𝔞 (D * (two * r) * (Z_den * num 9) * (Z_den * Z_den * m_lift)) * zsl lower

theorem pay_cubic_volume_fees (r ℓ D K F f g a Z L A R : PTm n)
    (reserve : Γ ⊢[PRAAx] le (num 11 * r * ℓ + num 4) (r * K))
    (jet : Γ ⊢[PRAAx] le (D * f * a * A) (num 8 * ℓ * (F * F * F)))
    (round : Γ ⊢[PRAAx] le (D * R) (ℓ * F))
    (loss : Γ ⊢[PRAAx] le (D * g * a * (L * L * L)) (ℓ * (Z * Z * Z))) :
    Γ ⊢[PRAAx] le
      ((num 9 * Z * Z * Z) * (F * F * F) * num 4 +
        D * r * ((num 9 * Z * Z * Z) * (f * a * A + two * F * F * R) +
          two * (F * F * F) * g * a * (L * L * L)))
      ((num 9 * Z * Z * Z) * (F * F * F) * (r * K)) := by
  have budget := mul_le_mul_left (num 9 * Z * Z * Z * (F * F * F)) reserve
  have e := mul_le_mul_left (r * (num 9 * Z * Z * Z)) jet
  have t := mul_le_mul_left (two * r * (num 9 * Z * Z * Z) * F * F) round
  have l := mul_le_mul_left (two * r * (F * F * F)) loss
  ipra_le sl budget + sl e + sl t + sl l + 7 * 𝔞 (Z * Z * Z * F * F * F * r * ℓ)

theorem settle_volume_fees
    (r ℓ D K E F S_far Z_den m_lift g_places a k c A_log P_log L_base H U round_term : PTm n)
    (cost t : ZT n) (f : PTm n)
    (paid : Γ ⊢[PRAAx] volumeComparison cost t r K D E F S_far m_lift a k c H P_log U)
    (reserve : Γ ⊢[PRAAx] le (num 11 * r * ℓ + num 4) (r * K))
    (jet : Γ ⊢[PRAAx] le (D * f * a * pw A_log (num 3)) (num 8 * ℓ * (F * F * F)))
    (round : Γ ⊢[PRAAx] le (D * round_term) (ℓ * F))
    (loss : Γ ⊢[PRAAx] le (D * g_places * a * (L_base * L_base * L_base)) (ℓ * (Z_den * Z_den * Z_den))) :
    Γ ⊢[PRAAx] meshPriceCheck r D one (chainDivisor F E m_lift) F
      Z_den S_far m_lift g_places a L_base round_term cost t
      (chainCredit F f E m_lift a k c A_log P_log S_far H U zero) := by
  have charge := pay_cubic_volume_fees r ℓ D K F f g_places a Z_den L_base (pw A_log (num 3))
    round_term reserve jet round loss
  dsimp only [volumeComparison, chainCredit, chainDivisor, meshPriceCheck, meshPriceTarget] at paid charge ⊢
  ipra_zle 𝔞 (two * F * F * m_lift * (num 9 * Z_den * Z_den * Z_den)) * zsl paid +
    𝔞 (two * S_far * E * m_lift) * sl charge

#print axioms HeightBudget.split
#print axioms budgetScale_pos
#print axioms padded_arch_price_eq
#print axioms jointVolumePrice_of_separate
#print axioms cancel_volume_budget
#print axioms diagram_surplus_exact_price
#print axioms HeightBudget.balance_meshPriceCheck
#print axioms archCredit_lower
#print axioms archCredit_apply_meshPriceCheck
#print axioms directionCredit_compare
#print axioms directionCredit_apply_meshPriceCheck
#print axioms chainCredit_reduced
#print axioms chainCredit_apply_meshPriceCheck
#print axioms pay_cubic_volume_fees
#print axioms settle_volume_fees

end LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
