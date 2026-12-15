import IPRADerivations.Algebra.FiniteFields.CyclotomicRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorUpper

/-!
# Frobenius degree divisibility over `F_p`

General finite-field Frobenius degree divisibility over `WordField`:
* `degree_dvd_of_frobenius_fix`: if `(e, a)` is a valid irreducible over `F_p` and the generator
  `x = point p e a` satisfies `x^(p^K) = x`, then `e ∣ K`.
* `degree_dvd_of_power_one`: if `1 ≤ g ∣ p^K − 1` and `x^g = 1`, then `e ∣ K`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- If a valid irreducible `(e, a)` over `F_p` has generator fixed by `K` Frobenius steps
(`x^(p^K) = x`), then `e ∣ K`. -/
theorem degree_dvd_of_frobenius_fix {p K e a : PTm k}
    (f : Γ ⊢[PRAAx] WordField.valid p e a)
    (hfix : Γ ⊢[PRAAx] WordField.conjugate p e a (WordField.Annihilator.point p e a) K ≐
      WordField.Annihilator.point p e a) :
    Γ ⊢[PRAAx] dvd e K := by
  have hp2 := WordField.base f
  have hp := WordField.pos f
  have he1 := f.andE₂.andE₁
  let x := WordField.Annihilator.point p e a
  have hxlt := WordField.Annihilator.point_lt f
  have hdivK := div_mod_at (Γ := Γ) (x := K) (Common.pos_of_one_le he1)
  let q := quo K e; let r := rem K e
  have hKe : Γ ⊢[PRAAx] K ≐ r + e * q := hdivK.andE₁.eqTrans (add_comm _ _)
  have hy := frobenius_iter f (WordField.power_lt f x (pw p r)) q
  have hfixR : Γ ⊢[PRAAx] WordField.conjugate p e a x r ≐ x := by
    have hpwr : Γ ⊢[PRAAx] WordField.power p e a (WordField.power p e a x (pw p r)) (pw p (e * q)) ≐
        WordField.conjugate p e a x K :=
      (WordField.power_mul f hxlt _ _).eqSymm.eqTrans
        (power_congr ((pw_add p r (e * q)).eqSymm.eqTrans (congrAp2 powF hKe.eqSymm (.eqRefl p))))
    exact hy.eqSymm.eqTrans (hpwr.eqTrans hfix)
  refine .orE (zero_or_succ r) Prf.hyp0 ?_
  let Δ := (r ≐ succ (pred r)) :: Γ
  have hr1 : Δ ⊢[PRAAx] le (succ zero) r := Order.zero_lt_of_eq_succ Prf.hyp0
  have hrmlt : Δ ⊢[PRAAx] lt r e := hdivK.andE₂.wk
  have fg := f.wk (ψ := r ≐ succ (pred r))
  have hm := WordField.maximal_mem fg
  have hiter := WordField.Annihilator.iterate_field fg hfixR.wk hm.andE₁
  have hret := WordField.repeat_gap fg hm (zero_lt_pw hp.wk r)
    ((WordField.at_one fg hm.andE₁).eqTrans hiter.eqSymm)
  have hsz1 : Δ ⊢[PRAAx] le (succ zero) (WordField.size p r) :=
    Common.one_le_monus_of_lt (succ zero) (pw p r) (lt_of_lt_of_le hp2.wk (le_base_pw hr1))
  have hord := WordField.minimal p e a (WordField.maximal p e a) (WordField.size p r) hsz1 hret
  have hle : Δ ⊢[PRAAx] le (WordField.size p e) (WordField.size p r) :=
    le_congr (WordField.cyclic fg).andE₂ (.eqRefl _) hord
  exact .botE _ (le_lt_absurd _ hle (WordField.Annihilator.size_lt hp2.wk hrmlt))

/-- If the generator `x = point p e a` satisfies `x^g = 1` with `1 ≤ g ∣ p^K − 1`, then `e ∣ K`. -/
theorem degree_dvd_of_power_one {p K e a g : PTm k}
    (f : Γ ⊢[PRAAx] WordField.valid p e a)
    (hg : Γ ⊢[PRAAx] le (succ zero) g)
    (hgp : Γ ⊢[PRAAx] dvd g (monus (pw p K) (succ zero)))
    (hpowg : Γ ⊢[PRAAx] WordField.power p e a (WordField.Annihilator.point p e a) g ≐ succ zero) :
    Γ ⊢[PRAAx] dvd e K := by
  have hp := WordField.pos f
  let x := WordField.Annihilator.point p e a
  have hxlt := WordField.Annihilator.point_lt f
  have hpk := DiophantineNumberTheory.Coprime.eq_of_dvd' (Common.pos_of_one_le hg) hgp
  have hpowP : Γ ⊢[PRAAx] WordField.power p e a x (monus (pw p K) (succ zero)) ≐ succ zero :=
    (power_congr hpk).eqTrans
      ((WordField.power_mul f hxlt g _).eqTrans
        ((power_base_congr _ hpowg).eqTrans (WordField.one_power f _)))
  have hpkpos : Γ ⊢[PRAAx] le (succ zero) (pw p K) := pw_one_le hp K
  have hpksucc : Γ ⊢[PRAAx] pw p K ≐ succ (monus (pw p K) (succ zero)) :=
    ((eq_add_of_le hpkpos).eqTrans ((succ_add zero _).eqTrans (congrSucc (zero_add _))))
  have hfixK : Γ ⊢[PRAAx] WordField.conjugate p e a x K ≐ x :=
    (power_congr hpksucc).eqTrans
      ((WordField.advance p e a x _).eqTrans
        ((rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) hpowP (.eqRefl x)) :
            Γ ⊢[PRAAx] WordField.mul p e a (WordField.power p e a x (monus (pw p K) (succ zero))) x ≐
              WordField.mul p e a (succ zero) x).eqTrans
          (WordField.left_one f hxlt)))
  exact degree_dvd_of_frobenius_fix f hfixK

#print axioms degree_dvd_of_frobenius_fix
#print axioms degree_dvd_of_power_one

end LeanProofs.IPRA.Algebra.FiniteFields
