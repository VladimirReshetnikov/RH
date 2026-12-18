import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixTableau

/-!
# A small evaluation on a bounded cyclotomic grid

Fix one integral action of order p^(H+1). The search for h and the
last index j depends only on that action and the input coefficients.
An integral synthetic-division tableau and a consecutive-difference
triangle at that one h then suffice. The selected entry of row zero
has gauge at most the original Gauss value plus 1/C.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrimePowerGauss (denom denom_pos subst_denom limit)
open RationalCyclicAction (exponent exponent_bound exponent_unit)
open RationalCyclotomicLattice (localValue action)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m h H x y z N j r C L B : PTm n} {A F D : PTm 2}

def gauss (A : PTm 2) (p U m H x N r L : PTm n) :=
  gaussVal (coefficients A) N (data p U m H x) r L
ipra_subst gauss [subst_gaussVal,subst_data]

def choose (A : PTm 2) (p U m H x N C L B : PTm n) :=
  PrimePowerGauss.level (coefficients A) N (data p U m H x) p (p*C) L B
ipra_subst choose [PrimePowerGauss.subst_level,subst_data]

def last (A : PTm 2) (p U m H x N h : PTm n) :=
  gaussMaxIdx (coefficients A) N (data p U m H x) one (denom p h)
ipra_subst last [subst_gaussMaxIdx,subst_data,subst_denom]

def selected (D : PTm 2) (p U m H z j : PTm n) :=
  DividedDifferences.node (values D) (data p U m H z) j
ipra_subst selected [DividedDifferences.subst_node,subst_data]

def tableau (A F D : PTm 2) (p U m H h x y z N : PTm n) :=
  let j := last A p U m H x N h
  initial A F x y N ⋏ quotients F D p U m H h y z N j ⋏ differences D p U m H h z j
ipra_subst tableau [subst_initial,subst_quotients,subst_differences,subst_last]

theorem grid_of_tableau (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (small : Γ ⊢[PRAAx] lt (last A p U m H x N h) (pw p h))
    (q : Γ ⊢[PRAAx] tableau A F D p U m H h x y z N) :
    Γ ⊢[PRAAx] PrimePowerGauss.grid (coefficients A) (weights F) (values D)
      N (data p U m H x) (source p U m H h y) (data p U m H z) p h :=
  .andI (seed_of_initial p U m H h q.andE₁)
    (.andI (chain_of_quotients hp t hh q.andE₂.andE₁)
      (triangle_of_differences hp t hh small q.andE₂.andE₂))

theorem choose_spec (hp : Γ ⊢[PRAAx] prime p) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (gauss A p U m H x N r L) (valFin B one)) :
    let h := choose A p U m H x N C L B
    Γ ⊢[PRAAx] le L h ⋏ lt h (limit L (p*C) B) ⋏ lt (last A p U m H x N h) (pw p h) := by
  have a := PrimePowerGauss.cap_of_slope hp.andE₁ hr hL cap
  have b := PrimePowerGauss.level_spec hp.andE₁
    (Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) hC) hL a
  exact .andI b.andE₁ (.andI b.andE₂.andE₁ (PrimePowerGauss.fits hp.andE₁ hC b.andE₂.andE₂))

private theorem compare_gauss (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (hh : Γ ⊢[PRAAx] le L h) (A : PTm 2) (U m H x N : PTm n) :
    Γ ⊢[PRAAx] valLE (gauss A p U m H x N one (denom p h)) (gauss A p U m H x N r L) := by
  refine gaussVal_mono_slope _ _ _ _ _ _ _ (denom_pos h hp.andE₁) hL ?_
  have q := Common.pos_of_two_le hp.andE₁
  have e : Γ ⊢[PRAAx] le one (pred p) := by ipra_le sl hp.andE₁ with natEq q
  unfold denom
  have b := le_trans hh (le_of_lt (LeanProofs.IPRA.AnalyticNumberTheory.Valuation.lt_pw hp.andE₁ h))
  ipra_le sl b + 𝔞 (pw p h)*sl (Common.one_le_mul _ _ hr e)

theorem specialize (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hC : Γ ⊢[PRAAx] le one C) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p*C) B) H)
    (cap : Γ ⊢[PRAAx] valLE (gauss A p U m H x N r L) (valFin B one))
    (q : Γ ⊢[PRAAx] tableau A F D p U m H (choose A p U m H x N C L B) x y z N) :
    let h := choose A p U m H x N C L B
    let j := last A p U m H x N h
    let i := selected D p U m H z j
    Γ ⊢[PRAAx] le L h ⋏ lt h H ⋏ le i j ⋏ lt j (pw p h) ⋏
      lt (exponent p i) (pw p (succ h)) ⋏ val p (exponent p i) ≐ zero ⋏
      valLE (localValue p U m H (read D z zero i))
        (valAdd (gauss A p U m H x N r L) (valFin one C)) := by
  have s := choose_spec hp hC hr hL cap
  have hh := lt_of_lt_of_le s.andE₂.andE₁ large
  have grid := grid_of_tableau hp t (le_of_lt hh) s.andE₂.andE₂ q
  have result := PrimePowerGauss.specialize hp.andE₁ hC hL
    (PrimePowerGauss.cap_of_slope hp.andE₁ hr hL cap) grid
  have row := result.andE₂.andE₂.andE₂
  have ltNode := lt_of_le_of_lt row.andE₁ s.andE₂.andE₂
  refine .andI s.andE₁ (.andI hh (.andI row.andE₁ (.andI s.andE₂.andE₂
    (.andI (exponent_bound hp.andE₁ ltNode) (.andI (exponent_unit _ hp.andE₁) ?_)))))
  exact valLE_trans (valEq_of_eq (values_at D p U m H z zero _)).andE₂
    (valLE_trans row.andE₂ (valAdd_mono (compare_gauss hp hr hL s.andE₁ A U m H x N) (valLE_refl _)))

#print axioms grid_of_tableau
#print axioms choose_spec
#print axioms specialize

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
