import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStagePlainPrice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.CollisionCredit

/-! # The threshold for the prime-power columns of the augmented source

Reserve a share of the source power at each lift. This pays for every
collision column, even when the original loss has multiplier one.
The unmarked comparison will supply zero row charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (collisionCredit net_price_credit)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open ClassOneMarks (live_size)
open PrimeRemainderAdmissibleMultiple (weightBase)
open SiteRead (tableBounds exactCounts)
open TerminalNullChoice.Stage (columnOffset boxOffset)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem augmented_price_le (L cost : PTm n)
    (hp : Γ ⊢[PRAAx] le one a.p)
    (large : Γ ⊢[PRAAx] le (two*a.p) (phi a.D*(a.x*a.b))) :
    let w := collisionCredit a.p (phi a.D*(a.x*a.b))
    Γ ⊢[PRAAx] zle (a.price L L cost zero (ZT.ofNat w))
      (a.price L zero cost zero (ZT.ofNat zero)) := by
  intro w
  unfold price
  exact net_price_credit _ _ _ _ _ _ _ _ _ hp large
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ (live_size a.q a.D a.marks)))

theorem augmented_threshold (t V G Z L H X Y R : PTm n)
    (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (hp : Γ ⊢[PRAAx] le a.p a.N)
    (hN : Γ ⊢[PRAAx] le (num 4) a.N) (sites : Γ ⊢[PRAAx] le a.D a.N)
    (rankSize : Γ ⊢[PRAAx] le a.rank a.N)
    (scale : Γ ⊢[PRAAx] le (pw a.N (num 13)) a.b)
    (base : Γ ⊢[PRAAx] a.b ≐ weightBase a.D a.N)
    (hL : Γ ⊢[PRAAx] le one L) (hlN : Γ ⊢[PRAAx] le L a.N)
    (hH : Γ ⊢[PRAAx] le one H) (positive : Γ ⊢[PRAAx] le one R)
    (level : Γ ⊢[PRAAx] le (num 11*H) X)
    (small : a.branch = .ramified →
      (Γ ⊢[PRAAx] le (a.p*L) a.x ⋏ le (a.p*L*succ a.m) a.N))
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    let Q := phi a.D
    let B := columnOffset a.m a.h a.j a.g
    let J := boxOffset a.m a.h a.j a.g
    let U := Q*(a.x*a.b)
    let w := collisionCredit a.p U
    let cost := slotCost a.p Q a.rank (a.traceDegree t V a.rank G Z)
    (Γ ⊢[PRAAx] le (L*(a.b+B)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.N*L*(B+J)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] a.p*Y ≐ two*fact a.N*(two*U*X*R)) →
    (Γ ⊢[PRAAx] zle (a.commonThreshold L H Y - ZT.ofNat w) (a.lower cost zero)) := by
  intro Q B J U w cost size offset loss
  have plain := a.plain_price L zero R H X t V G Z ok hN sites rankSize scale base hp hL hlN
    positive (zero_le _) level small columns hist size offset
  have basePos := le_trans Common.one_le_two ok.andE₁.andE₁
  have square : Γ ⊢[PRAAx] le (two*a.p) a.b :=
    le_trans (le_congr (.eqRefl _) (Common.pw_two _).eqSymm
      (Common.mul_le_mul (le_trans ok.andE₁.andE₁ hp) hp))
      (le_trans (pw_le_pw_exp (le_trans basePos hp) (by ipra_le!)) scale)
  have hQ := phi_positive ok.andE₂.andE₂.andE₁
  have hx := ok.andE₂.andE₂.andE₂.andE₁
  have large : Γ ⊢[PRAAx] le (two*a.p) U := by
    ipra_le [U,Q] sl square + 𝔞 a.b*sl hx + 𝔞 (a.x*a.b)*sl hQ
  have paid := IntOrder.zle_trans (IntOrder.zle_scale H (a.augmented_price_le L cost basePos large)) plain
  have result := a.threshold_le L H Y _ L cost zero (ZT.ofNat w)
    ok hq hd hp hL hH (a.covered_of_le ok (le_refl L)) loss paid
  ipra_zle zsl result

#print axioms augmented_price_le
#print axioms augmented_threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
