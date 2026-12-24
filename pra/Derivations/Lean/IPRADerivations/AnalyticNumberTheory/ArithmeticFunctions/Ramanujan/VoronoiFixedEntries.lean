import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSelectedFactors

/-! # Reading a single list of prime labels on each Jacobi support -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr)
open ModularArithmetic (selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q h M m j t u a v w : PTm n}

theorem unit_of_mask (on : Γ ⊢[PRAAx] primeMask q h M j t u ≐ one) :
    Γ ⊢[PRAAx] gcd u M ≐ one := by
  ipra_cases (eq_or_ne (gcd u M) one) as [yes,no] with [on]
  · exact yes
  · unfold primeMask at on
    exact .botE _ (succ_ne_zero (a := zero)
      (on.eqSymm.eqTrans ((congrMul (.eqRefl _) (eqb_of_ne no)).eqTrans (mul_zero _))))

variable (V C G : PTm 2) (x : ZB)

def primeLabels (M m v a w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (x.val (var 0) (Syn.shift v) - ZT.ofNat (inst2 C (var 0) (Syn.shift a)))) ⋏
    (inst2 V (inst2 C (var 0) (Syn.shift a)) (Syn.shift w) ≐ inst2 G (var 0) (Syn.shift a)))
ipra_subst primeLabels [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,ZT.subst_sub,ZT.subst_ofNat,
  ZB.subst_val,subst_inst2]

private theorem select_label (q h j t : PTm n)
    (data : Γ ⊢[PRAAx] (gcd u M ≐ one) ⟶
      dvd m (zabs (x.val u v - ZT.ofNat (inst2 C u a))) ⋏ (inst2 V (inst2 C u a) w ≐ inst2 G u a)) :
    let z := pairT j (pairT t (factorData q h M a w))
    Γ ⊢[PRAAx] selected V m w (primeMask q h M j t u) (x.val u v)
      (inst2 (chooseFactor C zero) u z) (inst2 (chooseFactor G V) u z) := by
  intro z
  refine .andI (.impI ?_) (.impI ?_)
  · have off : (primeMask q h M j t u ≐ zero) :: Γ ⊢[PRAAx] primeMask q h M j t u ≐ zero := .hyp0
    refine .andI ((omitted_factor C zero a w off).eqTrans ?_) (omitted_factor G V a w off)
    simp only [inst2,ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  · have on : (primeMask q h M j t u ≐ one) :: Γ ⊢[PRAAx] primeMask q h M j t u ≐ one := .hyp0
    have eq := chosen_factor C zero a w on
    have real := data.wk.impE (unit_of_mask on)
    refine .andI (dvd_congr (zabs_congr ?_) real.andE₁)
      ((congrInst2 V eq (.eqRefl w)).eqTrans (real.andE₂.eqTrans (chosen_factor G V a w on).eqSymm))
    ipra_lc natEq eq

theorem fixed_entries (op : PTm 3) (q h j t : PTm n)
    (data : Γ ⊢[PRAAx] primeLabels V C G x M m v a w) :
    Γ ⊢[PRAAx] (fixedProducts V op C G).entries x q h M m j t v w
      (pairT j (pairT t (factorData q h M a w))) := by
  unfold ProductLabels.entries
  ipra_enter [hu] using [subst_pairT,subst_factorData]
  exact select_label V C G x _ _ _ _ (data.allOpen.wk.impE hu)

#print axioms unit_of_mask
#print axioms subst_primeLabels
#print axioms fixed_entries

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
