import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPivot

/-! Row recovery at position j. Entries on the complement
are already known, and on the chain the j-th test column is
zero above j. Its diagonal is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trailing_terms (X : PTm 3) (v w h d : PTm 2) (p N L z j x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (l : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (s : Γ ⊢[PRAAx] supported v h p N z j (pairT j z))
    (b : Γ ⊢[PRAAx] afterEq w p N L x y) :
    Γ ⊢[PRAAx] afterEq (mixed w v) p N j (pairT x (pairT j z)) (pairT y (pairT j z)) := by
  unfold afterEq
  ipra_enter [hi,hj] with [hp,a,l,s,b] using [subst_supported,subst_flag,subst_afterEq]
  ipra_rw [mixed_at,mixed_at] using [subst_inst2]
  ipra_scope i sh Δ shifting [L,p]
  ipra_cases (lt_or_le L' i) as [extra,chain] with [hp,hi,hj,a,l,s,b]
  · exact rem_mul_congr (Common.pos_of_two_le hp) (after_at _ _ _ _ _ _ _ b hi extra) (.eqRefl _)
  · have level := level_at _ _ _ _ _ _ _ _ a l chain
    have hz := (beyond _ _ _ _ _ _ _ _ s hi (lt_congr (.eqRefl _) level.eqSymm hj)).eqTrans
      (rem_zero p').eqSymm
    have pos := Common.pos_of_two_le hp
    refine (rem_mul_congr pos (.eqRefl _) hz).eqTrans (Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _) hz.eqSymm))
    ipra_rw [mul_zero,mul_zero]

theorem row_entry (X : PTm 3) (v w h d : PTm 2) (p N L z j x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (l : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (u : Γ ⊢[PRAAx] units d p L z) (hj : Γ ⊢[PRAAx] le j L)
    (lead : Γ ⊢[PRAAx] leading v h d p N z j)
    (known : Γ ⊢[PRAAx] equalMod w p j x y)
    (extra : Γ ⊢[PRAAx] afterEq w p N L x y)
    (obs : Γ ⊢[PRAAx] rem (dot w v N x (pairT j z)) p ≐ rem (dot w v N y (pairT j z)) p) :
    Γ ⊢[PRAAx] rem (inst2 w j x) p ≐ rem (inst2 w j y) p := by
  have level := level_at _ _ _ _ _ _ _ _ a l hj
  have high := support_of_leading _ _ _ _ _ _ _ lead level
  have back := trailing_terms _ _ _ _ _ _ _ _ _ _ _ _ hp a l high extra
  have front : Γ ⊢[PRAAx] equalMod (mixed w v) p j (pairT x (pairT j z)) (pairT y (pairT j z)) := by
    unfold equalMod
    ipra_enter [hi] with [hp]
    ipra_rw [mixed_at,mixed_at] using [subst_inst2]
    exact rem_mul_congr (Common.pos_of_two_le hp) (known.allOpen.wk.impE hi) (.eqRefl _)
  have fit := lt_of_le_of_lt hj hn
  have e := sum_pivot _ _ _ _ _ _ hp fit front back obs
  ipra_rw [mixed_at,mixed_at,mul_comm (inst2 w j x),mul_comm (inst2 w j y)] at e using [subst_inst2]
  have diag := at_front _ _ _ _ _ _ _ _ lead fit (le_congr (.eqRefl _) level.eqSymm (le_refl j))
  ipra_rw [eqb_of_eq (Prf.eqRefl (Γ := Γ) j),one_mul] at diag
  have first : Γ ⊢[PRAAx] units d p j z := by
    unfold units
    ipra_enter [hi] with [hj]
    exact u.allOpen.wk.impE (lt_of_lt_of_le hi hj)
  have pos := Common.pos_of_two_le hp
  exact cancel_pivot _ _ _ _ hp (unit_product _ _ _ _ hp first)
    ((rem_mul_congr pos diag.eqSymm (.eqRefl _)).eqTrans (e.eqTrans (rem_mul_congr pos diag (.eqRefl _))))

#print axioms row_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
