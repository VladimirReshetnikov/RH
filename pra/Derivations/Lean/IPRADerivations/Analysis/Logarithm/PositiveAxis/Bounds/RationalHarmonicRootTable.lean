import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRootFamily
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRootPrice
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicPrices

/-! # Bounding a table of dyadic root prices by the original logarithms

Only the logarithm of the absolute value of each rational factor
is needed. The bound applies at every index and every parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open RationalPrimeValuation (nonzero)
open RationalProductNormalization (rootT rootB)
open RationalSupMetric (numeratorOf denominatorOf denominatorOf_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def absolutePrice (y D : PTm n) :=
  harmonicCeiling (zabs (numeratorOf y)) (denominatorOf y) D D

theorem absolutePrice_under (y D : PTm n)
    (hy : Γ ⊢[PRAAx] nonzero y) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D (absolutePrice y D) :=
  under_harmonic_ceiling hd hd hy (denominatorOf_positive y)

theorem absolutePrice_le (y D : PTm n) (a : ZT n)
    (hy : Γ ⊢[PRAAx] nonzero y) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D a) :
    Γ ⊢[PRAAx] zle (absolutePrice y D) (a+ZT.ofNat (num 3)) := by
  have room : Γ ⊢[PRAAx] le (two*D+D) (num 3*D) := by ipra_le 0
  have back := under_reverse_ceiling (A := zabs (numeratorOf y)) hd hd room hy (denominatorOf_positive y)
  ipra_zle [absolutePrice] zsl (under_compare hd cap back (le_refl _))

theorem root_prices_at (f : PTm 2) (e D : PTm 1) (i x : PTm n)
    (hy : Γ ⊢[PRAAx] nonzero (inst2 f i x))
    (he : Γ ⊢[PRAAx] le one (Syn.subst (fun _ => x) e))
    (hd : Γ ⊢[PRAAx] le one (Syn.subst (fun _ => x) D)) :
    let y := inst2 f i x
    let k := Syn.subst (fun _ => x) e
    let d := Syn.subst (fun _ => x) D
    let A := harmonicPrices (rootT f e) (rootB f e) D
    Γ ⊢[PRAAx] zle (ZT.ofNat k*(A.val i x-ZT.ofNat d))
      (absolutePrice y d+ZT.ofNat (k*(two*d+num 3))) := by
  intro y k d A
  have read : Syn.subst ![i,x] (Syn.shift e) = k := by
    rw [Syn.subst_shift]
    unfold k
    congr 1
    funext j
    fin_cases j
    rfl
  have top : inst2 (rootT f e) i x = rootCapTop y k := by
    unfold y inst2 rootT
    rw [subst_rootCapTop,read]
  have bottom : inst2 (rootB f e) i x = rootCapBottom y k := by
    unfold y inst2 rootB
    rw [subst_rootCapBottom,read]
  have bound := dyadic_root_price y k d (absolutePrice y d) hy he hd (absolutePrice_under y d hy hd)
  unfold A
  rw [harmonicPrices_at,top,bottom]
  ipra_zle zsl bound

theorem root_prices_of_cap (f : PTm 2) (e D : PTm 1) (i x : PTm n) (a : ZT n)
    (hy : Γ ⊢[PRAAx] nonzero (inst2 f i x))
    (he : Γ ⊢[PRAAx] le one (Syn.subst (fun _ => x) e))
    (hd : Γ ⊢[PRAAx] le one (Syn.subst (fun _ => x) D)) :
    let y := inst2 f i x
    let k := Syn.subst (fun _ => x) e
    let d := Syn.subst (fun _ => x) D
    let A := harmonicPrices (rootT f e) (rootB f e) D
    (Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) d a) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat k*(A.val i x-ZT.ofNat d)) (a+ZT.ofNat (k*(two*d+num 6)))) := by
  intro y k d A cap
  have cost := root_prices_at f e D i x hy he hd
  ipra_zle zsl cost + zsl (absolutePrice_le y d a hy hd cap) + 3*sl he

#print axioms root_prices_of_cap
#print axioms absolutePrice_under
#print axioms absolutePrice_le
#print axioms root_prices_at

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
