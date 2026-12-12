import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitCover

/-! If the defining monic vanishes at a generator then every
nonzero residue is a power of X, and no product of two such
residues is zero. Apply the least-annihilator certificate to the
whole quotient to obtain the packet irreducibility bit. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H w x u v : PTm n}

theorem product_nonzero (h : Γ ⊢[PRAAx] realization p d H w x)
    (hu : Γ ⊢[PRAAx] member p d u) (hv : Γ ⊢[PRAAx] member p d v) :
    Γ ⊢[PRAAx] neg (mul p d w u v ≐ zero) := by
  let i := index p d w u
  let j := index p d w v
  have t : Γ ⊢[PRAAx] residue p d w (i+j) ≐ mul p d w (residue p d w i) (residue p d w j) :=
    Annihilator.pow_sum (quotient h.andE₁ h.andE₂.andE₁) (root_lt h.andE₁ h.andE₂.andE₁) i j
  have a : Γ ⊢[PRAAx] residue p d w i ≐ u := (covers h hu).andE₂
  have b : Γ ⊢[PRAAx] residue p d w j ≐ v := (covers h hv).andE₂
  ipra_rw [a,b] at t using [subst_mul]
  exact .impI ((regular h (i+j)).andE₂.wk.impE (t.wk.eqTrans .hyp0))

theorem no_short (h : Γ ⊢[PRAAx] realization p d H w x) :
    Γ ⊢[PRAAx] le (pw p d) (Annihilator.first p d w one) := by
  have r := quotient h.andE₁ h.andE₂.andE₁
  ipra_obtain ⟨f,_,nz,hit⟩ := Annihilator.chosen r (identity h.andE₁)
  ipra_cases (lt_or_le (Annihilator.first p d w one) (pw p d)) as [low,ok] with [h,r,f,nz,hit]
  · exact .botE _ ((product_nonzero h (.andI low f.andE₂)
      (.andI (Annihilator.act_lt r _ _) nz)).impE hit)
  · exact ok

theorem least (h : Γ ⊢[PRAAx] realization p d H w x) :
    Γ ⊢[PRAAx] Annihilator.least p d w one d w one := by
  have r := quotient h.andE₁ h.andE₂.andE₁
  have u := identity h.andE₁
  exact .andI r (.andI r.andE₂.andE₁ (.andI (le_refl _) (.andI h.andE₂.andE₁
    (.andI (no_short h) (.andI u.andE₁ (.andI (product_nonzero h u u)
      (Annihilator.modulus_action r (Annihilator.act_lt r _ _))))))))

theorem field (h : Γ ⊢[PRAAx] realization p d H w x) : Γ ⊢[PRAAx] valid p d w :=
  .andI h.andE₁.andE₁ (.andI h.andE₁.andE₂.andE₁ (.andI h.andE₂.andE₁
    (Annihilator.irreducible (least h) (identity h.andE₁).andE₁)))

#print axioms product_nonzero
#print axioms least
#print axioms field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
