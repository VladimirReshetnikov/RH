import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialCosts

/-! Assemble the first-disk comparison before any choice of the
spectral program. All clock and geometry tests belong to the fixed
base datum. The disk coordinate only enters the two exponent reads. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialPaid

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightValue (windowSide)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourInitialChart (s a b j)
open RHContourInitialCosts (weight digits degree mesh kernel real signed budget)
open RHContourInitialPrime (count count_eq)
open RHContourInitialProfile (cutoff barrier reserve cap paid)
open RHContourInitialSplit (table)
open RHContourInitialTransfer (source)
open RHContourInitialVertex (prime)
open RHContourInitialWindow (window_at)
open RHContourMellinExplicitCompare (cost)
open RHContourMellinWindow (weightBody data subst_data subst_nodeDen)
open RHContourQuery (same)
open RHContourQueryRows (denominator)
open RHContourRealBound (path)
open RHContourRealHorizon (tall)
open RHContourRealIndex (indexed)
open RHContourShortCompare (spectralPoint)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g h : Grid) (r : PTm 1)

def guards (x y k L m p W C E D K κ f A H : PTm n) : Fm PTm n :=
  path g x W C E D ⋏ le two W ⋏ le (num 128) (E*D) ⋏
  nodeDen g x ≐ nodeDen h y ⋏ scalarAt g.offset x ≐ zero ⋏
  scalarAt r x ≐ data y p C E K κ f ⋏
  bounded K A one ⋏ bounded κ H one ⋏ bounded (reciprocal f) one one ⋏
  source h k y L m ⋏ tall g (count g k x) x ⋏ le (succ (m+m)) k ⋏
  le (mesh k m K κ) (scalarAt h.gridClock y) ⋏
  le (num 3*scalarAt h.gridClock y) (scalarAt h.logClock y) ⋏
  le (kernel k m K κ) p ⋏ p ≐ scalarAt g.kernelClock x ⋏
  le (scalarAt g.gridClock x+kernel k m K κ) (scalarAt g.logClock x)

ipra_subst guards [subst_scalarAt,subst_data,subst_nodeDen]

theorem source_at (k y₀ y L m : PTm n) (base : Γ ⊢[PRAAx] source h k y₀ L m)
    (fixed : Γ ⊢[PRAAx] same h y₀ y) : Γ ⊢[PRAAx] source h k y L m := by
  unfold same RHContourQuery.sameSource at fixed
  ipra_rcases fixed as ⟨⟨_,_,cut,sm,hor⟩,ho,hv,hp⟩
  simp only [source] at base ⊢
  ipra_transport base with [cut,sm,hor,ho,hv,hp]

variable (u B : PTm 1)

theorem window (x y₀ y d k L m p W C E D K κ f A H v : PTm n)
    (input : Γ ⊢[PRAAx] guards g h r x y₀ k L m p W C E D K κ f A H)
    (fixed : Γ ⊢[PRAAx] same h y₀ y)
    (hv : Γ ⊢[PRAAx] bounded v (num 64) one)
    (readZ : Γ ⊢[PRAAx] scalarAt u y ≐ spectralPoint (a W E D v) (b W E D v) (j W E D v))
    (readB : Γ ⊢[PRAAx] scalarAt B y ≐ b W E D v*b W E D v) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (table g (indexed (weightBody h) r) (degree k m K κ d) (count g k x) x) v)
      (windowSide K (radiusPoint C E) κ f (s W E D v) (prime h u B (panels h (cutoff k) y) y))
      (one+cost A H) (unit m) := by
  unfold guards at input
  ipra_rcases input as ⟨route,hW,room,den,off,payload,hK,hκ,hf,base,height,lower,hm,h3,hp,obs,logs⟩
  let N := panels h (cutoff k) y
  have aligned := den.eqTrans (denominator h y₀ y fixed)
  have len : Γ ⊢[PRAAx] N ≐ count g k x :=
    (count_eq h k y).eqTrans (congrMul (.eqRefl _) aligned.eqSymm)
  have high : Γ ⊢[PRAAx] tall g N x := by ipra_transport height with [len.eqSymm]
  have src := source_at h k y₀ y L m base fixed
  have vEq := fixed.andE₂.andE₂.andE₁
  have pEq := fixed.andE₂.andE₂.andE₂
  have clk := le_congr (.eqRefl _) vEq hm
  have three := le_congr (congrMul (.eqRefl _) vEq) pEq h3
  have explicit := paid k m _ _ lower (le_trans (le_add_right _ _) clk) three
  have kt : Γ ⊢[PRAAx] le (digits k m K κ) (scalarAt h.logClock y) :=
    le_trans (le_add_left _ _) (le_trans clk (le_trans (by ipra_le!) three))
  have kp : Γ ⊢[PRAAx] le (digits k m K κ) (scalarAt g.kernelClock x) :=
    le_congr (.eqRefl _) obs (le_trans (le_add_left _ _) (le_trans (le_add_left _ _) hp))
  have rows := signed h y k L m p C E K κ f src route.andE₂.andE₁ hf
  have grid := real g x N k m K κ d len off high logs
  have total := window_at g h r u B x y₀ y (cutoff k) (succ k) _ m _ _ p W C E D K κ f
    (weight k K κ) A H v route hW room aligned off src.andE₁ payload fixed hv readZ readB
    grid kp kt rows.andE₁ (budget h y k m K κ) hK hκ hf explicit (cap k)
    (le_trans (le_add_right _ _) hp) rows.andE₂
  have e : Γ ⊢[PRAAx] table g (indexed (weightBody h) r) (degree k m K κ d) N x ≐
      table g (indexed (weightBody h) r) (degree k m K κ d) (count g k x) x := by ipra_rw [len]
  exact distance_congr (evaluate_congr e (.eqRefl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _) total

#print axioms window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialPaid
