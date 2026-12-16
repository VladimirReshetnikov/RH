import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameVolume
import IPRADerivations.Core.SumTactics

/-! # Explicit rational majorants for the frame factors

At rank i take b^f (Q/P)^(f(i+1)) / (i!)^f. Each denominator
is positive as soon as the lower clock numerator is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadBesselFactorials (series)
open SpreadLinkRatio (wide lifts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P Q b f : PTm n) := pairT (pairT P Q) (pairT b f)

def top : PTm 2 :=
  let f := sndT (sndT (var 1))
  pw (sndT (fstT (var 1))) (f*succ (var 0))*pw (fstT (sndT (var 1))) f

def bottom : PTm 2 :=
  let f := sndT (sndT (var 1))
  pw (fstT (fstT (var 1))) (f*succ (var 0))*pw (fact (var 0)) f

def numProd (P Q b k f ρ : PTm n) := segment top (data P Q b f) k (two*ρ+one)
def denProd (P Q b k f ρ : PTm n) := segment bottom (data P Q b f) k (two*ρ+one)

ipra_subst data
ipra_subst numProd
ipra_subst denProd

theorem top_at (P Q b f i : PTm n) :
    Γ ⊢[PRAAx] inst2 top i (data P Q b f) ≐ pw Q (f*succ i)*pw b f := by
  ipra_eval [top,data]

theorem bottom_at (P Q b f i : PTm n) :
    Γ ⊢[PRAAx] inst2 bottom i (data P Q b f) ≐ pw P (f*succ i)*pw (fact i) f := by
  ipra_eval [bottom,data,fact]

theorem positive (P Q b k f ρ : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (denProd P Q b k f ρ) := by
  unfold denProd segment
  ipra_prod_pos [hi] with [hp] using [subst_data]
  ipra_rw [inst2_offB_pair,bottom_at]
  exact Common.one_le_mul _ _ (pw_one_le hp _) (pw_one_le (Common.one_le_of_pos (fact_pos _)) _)

theorem rows (P Q b k f s : PTm n) :
    Γ ⊢[PRAAx] frameRows top bottom (data P Q b f) P Q b k f s := by
  ipra_enter [hi] using [subst_data]
  unfold frameRow
  ipra_rw [top_at,bottom_at]
  ipra_le!

theorem volume (P Q b k f ρ : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (hk : Γ ⊢[PRAAx] wide k (lifts ρ)) (hf : Γ ⊢[PRAAx] le one f)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b) :
    Γ ⊢[PRAAx] reverseVolume P Q k f ρ (numProd P Q b k f ρ) (denProd P Q b k f ρ)
      (series k (pred (lifts ρ))) b (f*(two*ρ+one+quo k (num 8))) ⋏
      le (two*(f*(two*ρ+one+quo k (num 8)))) (k*f) :=
  frame_volume top bottom _ P Q b k f ρ hp hq hk hf hb (rows _ _ _ _ _ _)

#print axioms positive
#print axioms volume

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
