import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixConstruction

/-!
# Selecting a small matrix Horner evaluation

Every integral coefficient list with a finite upper bound for its
Gauss value admits a computed unit exponent and level. They give a
Horner evaluation of gauge at most that Gauss value plus 1/C.
All values use the same high-order cyclotomic action.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open PrimePowerGauss (limit)
open RationalCyclicAction (exponent)
open RationalCyclotomicLattice (action localValue subst_localValue)
open RationalMatrixHorner (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H h x N i C r L B : PTm n} {A : PTm 2}

def pick (A : PTm 2) (p U m H h x N : PTm n) :=
  selected (dividedBody A) p U m H (packet p U m H h x N) (last A p U m H x N h)
ipra_subst pick [subst_selected,subst_packet,subst_last]

private theorem first_value (A : PTm 2) (p U m H h x N i : PTm n) :
    Γ ⊢[PRAAx] valEq (localValue p U m H (evaluate A p U m H h x N i N))
      (localValue p U m H (read (dividedBody A) (packet p U m H h x N) zero i)) := by
  ipra_rw [read_divided] using [subst_valEq,subst_localValue]
  exact valEq_refl _

theorem specialize_horner (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (a : Γ ⊢[PRAAx] integral A p m N x)
    (hC : Γ ⊢[PRAAx] le one C) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p*C) B) H)
    (cap : Γ ⊢[PRAAx] valLE (gauss A p U m H x N r L) (valFin B one)) :
    let h := choose A p U m H x N C L B
    let i := pick A p U m H h x N
    Γ ⊢[PRAAx] le L h ⋏ lt h H ⋏ lt i N ⋏ lt i (pw p h) ⋏
      lt (exponent p i) (pw p (succ h)) ⋏ val p (exponent p i) ≐ zero ⋏
      valLE (localValue p U m H (evaluate A p U m H h x N i N))
        (valAdd (gauss A p U m H x N r L) (valFin one C)) := by
  have hN := gaussVal_one_le_of_isFin _ _ _ _ (valIsFin_of_valLE_fin cap (valFin_isFin B one))
  have hh := lt_of_lt_of_le (choose_spec hp hC hr hL cap).andE₂.andE₁ large
  have s := specialize hp t hC hr hL large cap (build_tableau hp t (le_of_lt hh) hN a)
  have b := s.andE₂.andE₂
  have k := b.andE₂.andE₂
  refine .andI s.andE₁ (.andI hh (.andI (lt_of_le_of_lt b.andE₁ (gaussMaxIdx_lt _ _ _ _ hN))
    (.andI (lt_of_le_of_lt b.andE₁ b.andE₂.andE₁) (.andI k.andE₁ (.andI k.andE₂.andE₁ ?_)))))
  exact valLE_trans (first_value _ _ _ _ _ _ _ _ _).andE₁ k.andE₂.andE₂

#print axioms specialize_horner

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
