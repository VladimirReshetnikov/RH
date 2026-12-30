import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellTable

/-! # A series of polynomially weighted squared Gaussian samples

The code reads a finite table at each radius. Its hypotheses are
arithmetic conditions on the original inputs. They include no
convergence modulus, summation law or regularity assertion. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellTable

open_ipra

open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (bounded)
open GaussianShellSeries (regularShells tail)
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def address (len : PTm 2) : PTm 2 := pairT len (pairT (var 0) (var 1))
def seriesF (len A w a b : PTm 2) :=
  GaussianShellSeries.nameF (shellF A w a b) (address len)
def threshold (N d c : PTm n) := c * (two * (N+d) + one)

def row (len A w a b : PTm 2) (r x N d c : PTm n) : Fm PTm n :=
  valid A w b (inst2 len r x) (pairT r x) ⋏
    (le (threshold N d c) r ⟶
      (le (inst2 len r x) (pw (succ (two*r)) N) ⋏
        profile A w a b (inst2 len r x) (pairT r x) r d c))

def input (len A w a b : PTm 2) (x N d c : PTm n) : Fm PTm n :=
  .all (row len A w a b (var 0) (Syn.shift x) (Syn.shift N) (Syn.shift d) (Syn.shift c))

ipra_subst threshold
ipra_subst row
ipra_subst input [Syn.subst_shift,Syn.shift_subst]

theorem address_at (len : PTm 2) (r x : PTm n) :
    inst2 (address len) r x = pairT (inst2 len r x) (pairT r x) := by
  simp [address,inst2]

theorem input_at (len A w a b : PTm 2) (r x N d c : PTm n)
    (h : Γ ⊢[PRAAx] input len A w a b x N d c) : Γ ⊢[PRAAx] row len A w a b r x N d c := by
  ipra_elim h at r using [input,subst_row]

theorem shells_regular (len A w a b : PTm 2) (x N d c : PTm n)
    (h : Γ ⊢[PRAAx] input len A w a b x N d c) :
    Γ ⊢[PRAAx] regularShells (shellF A w a b) (address len) x := by
  refine .allI ?_
  rw [address_at]
  exact regular A w a b _ _ h.allOpen.andE₁

theorem bounded_at (len A w a b : PTm 2) (r x N d c p : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] input len A w a b x N d c)
    (hr : Γ ⊢[PRAAx] le (threshold N d c) r) : Γ ⊢[PRAAx]
    bounded (ap2 (shellF A w a b) p (inst2 (address len) r x)) one (unit r) := by
  rw [address_at]
  have cert := input_at len A w a b r x N d c h
  have size := cert.andE₂.impE hr
  exact sample_bound A w a b _ _ N d r c p hc hr size.andE₁ cert.andE₁ size.andE₂

theorem shells_tail (len A w a b : PTm 2) (x N d c : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] input len A w a b x N d c) :
    Γ ⊢[PRAAx] tail (shellF A w a b) (address len) (threshold N d c) x := by
  ipra_enter [hr,_hk] with [hc,h]
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  exact bounded_at len A w a b (var 1) (sh x) (sh N) (sh d) (sh c) (var 0) hc h
    (by simpa only [Syn.shift,sh,subst_threshold] using hr)

theorem series_regular (len A w a b : PTm 2) (x N d c : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] input len A w a b x N d c) :
    Γ ⊢[PRAAx] pointCN (seriesF len A w a b)
      (GaussianShellSeries.data (threshold N d c) x) :=
  GaussianShellSeries.regular _ _ _ _ (shells_regular len A w a b x N d c h)
    (shells_tail len A w a b x N d c hc h)

theorem series_regular_closed (len A w a b : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 3) ⟶ input len A w a b (var 0) (var 1) (var 2) (var 3) ⟶
      pointCN (seriesF len A w a b)
        (GaussianShellSeries.data (threshold (var 1) (var 2) (var 3)) (var 0))) :=
  closeUniv 4 (.impI (.impI (series_regular len A w a b _ _ _ _ Prf.hyp1 Prf.hyp0)))

#print axioms address_at
#print axioms input_at
#print axioms shells_regular
#print axioms bounded_at
#print axioms shells_tail
#print axioms series_regular
#print axioms series_regular_closed

end LeanProofs.IPRA.Analysis.GaussianShellTable
