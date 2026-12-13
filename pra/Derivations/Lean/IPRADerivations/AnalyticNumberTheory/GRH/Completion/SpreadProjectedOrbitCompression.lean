import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitMass

/-! Compression decreases the full sum of squared correlations even if the retained projector does not commute with any translate. Compare the two Gaussian bundle energies and clear their independent denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (comparison_of_cleared comparison_to_cleared)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalArgmin (rationalLE transitive)
open SpreadGramEntries (Coordinates)
open SpreadGramExchange (mass)
open SpreadGreedyStack (target)
open SpreadTranslatedTable (panel)
open SpreadTranslatedArray (coordinates cost funded all_blocks)
open SpreadTranslatedMoment (fourth limit budget)
open SpreadTranslatedUnitary (recorded action)
open SpreadAggregateOrbit (raw total cleared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadTranslateBundle (image compression)
open SpreadRealTrace (reads change_read)
open SpreadInducedAction (coisometry projection)

def ambient (S : PTm 3) (G M d y A H v : PTm n) :=
  rationalLE (total S G M d y) (RationalIntegerNormalization.normalize (ZT.ofNat (G*limit G d A H)) v)

theorem unit_read (q N D : PTm n) (e : Γ ⊢[PRAAx] reads q (ZT.ofNat N) D) :
    Γ ⊢[PRAAx] reads q (ZT.ofNat (one*N)) D := by
  refine change_read (.eqRefl _) ?_ e
  rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (one_mul (Γ := Γ) N)]

theorem compressed_sum (X Y : Coordinates) (T S : PTm 3) (Q G v M d x y R E : PTm n)
    (hc : Γ ⊢[PRAAx] coisometry Q v M)
    (pr : Γ ⊢[PRAAx] image T S Q G v M d x y)
    (hg : Γ ⊢[PRAAx] le one G) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one R) (he : Γ ⊢[PRAAx] le one E)
    (a : Γ ⊢[PRAAx] panel X T G v d (pairT zero x) x R)
    (b : Γ ⊢[PRAAx] panel Y S G M d (pairT zero y) y E) :
    Γ ⊢[PRAAx] rationalLE (total T G v d x) (total S G M d y) := by
  have hn := Common.one_le_mul _ _ hg hd
  have low := SpreadTranslateBundle.value X T _ _ _ _ _ _ hr a hd hn
  have high := SpreadTranslateBundle.value Y S _ _ _ _ _ _ he b hd hn
  exact SpreadMomentOrder.transfer _ _ _ _ _ _ _ _ one (le_refl _) (fourth_pos _ hr) (fourth_pos _ he)
    (cleared X T _ _ _ _ _ _ hr a hg hd) (cleared Y S _ _ _ _ _ _ he b hg hd)
    (unit_read _ _ _ low) (unit_read _ _ _ high) (compression T S _ _ _ _ _ _ _ hd (projection _ _ _ hc) pr)

theorem retained (T S : PTm 3) (Q G v M d x y A H : PTm n)
    (hc : Γ ⊢[PRAAx] coisometry Q v M)
    (pr : Γ ⊢[PRAAx] image T S Q G v M d x y)
    (hx : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (hy : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
    (tv : Γ ⊢[PRAAx] target x ≐ v) (tm : Γ ⊢[PRAAx] target y ≐ M)
    (dx : Γ ⊢[PRAAx] fstT (sndT x) ≐ d) (dy : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (hd : Γ ⊢[PRAAx] le one d)
    (b : Γ ⊢[PRAAx] ambient S G M d y A H v) :
    Γ ⊢[PRAAx] raw T G v d x A H :=
  transitive (compressed_sum _ _ T S _ _ _ _ _ _ _ _ _ hc pr
    (le_congr (.eqRefl _) hx (Common.one_le_succ _)) hd
    (funded T G v d x) (funded S G M d y)
    (all_blocks T _ _ _ _ hx tv dx zero) (all_blocks S _ _ _ _ hy tm dy zero)) b

#print axioms unit_read
#print axioms compressed_sum
#print axioms retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
