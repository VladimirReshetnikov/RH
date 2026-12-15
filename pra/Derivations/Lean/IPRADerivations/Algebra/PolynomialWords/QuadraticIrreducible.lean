import IPRADerivations.Algebra.PolynomialWords.IrreducibleCertificate
import IPRADerivations.Algebra.PolynomialWords.LinearRoots
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.RewriteTactics

/-! A quadratic without a residue root passes the monic irreducibility test.
The test only scans linear divisors, so this direction needs no primality hypothesis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.ConciseIPRA.PTm (app)
open HeckeColengthIrreducibleSearch (monicIrreducibleBit)
open HeckeColengthIrreducibleCertificate (monic_irreducible_word_of_no_proper_divisor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c a : PTm n}

/-- No residue below `p` satisfies `x² + c = 0` modulo `p`. -/
def noRoot (p c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift p) ⟶
    neg (rem (pw (var 0) two + Syn.shift c) (Syn.shift p) ≐ zero))

ipra_subst noRoot [Syn.subst_up_shift, rem, pw, two, one]

/-- The constant term of a rootless quadratic is nonzero modulo the base. -/
theorem noRoot_not_dvd (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] noRoot p c) :
    Γ ⊢[PRAAx] neg (dvd p c) := by
  unfold noRoot at h
  ipra_specialize h at zero as nz with [hp] using [neg,rem,pw]
  ipra_rw [pw_succ,mul_zero,zero_add] at nz using [neg]
  exact nz

#print axioms noRoot_not_dvd

/-- Reduce the constant digit before constructing the coefficient word. -/
theorem noRoot_mod (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] noRoot p c) :
    Γ ⊢[PRAAx] noRoot p (rem c p) := by
  unfold noRoot
  ipra_enter [hx,eq] with [hp,h] using [subst_noRoot, neg]
  unfold noRoot at h
  ipra_specialize h at (var 0) as miss with [hx] using [neg,rem,pw]
  refine miss.impE (Prf.eqTrans ?_ eq)
  have pos := Common.pos_of_one_le hp
  exact AnalyticNumberTheory.GRH.rem_add_congr pos (.eqRefl _) (rem_rem' _ pos).eqSymm

theorem no_linear_divisor (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] lt c p)
    (h : Γ ⊢[PRAAx] noRoot p c) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p one a two c) ≐ zero := by
  ipra_cases (bit_cases (divides_le_one p one a two c)) as [z,yes] with [hp,hc,h,ha]
  · exact z
  have hr := rem_lt (monus p a) p (le_trans le_one_two hp)
  unfold noRoot at h
  ipra_specialize h at (rootOf p a) as miss with [hr] using [neg,rem,pw]
  let N := succ (succ (two : PTm n))
  have test := res_of_divides hp ha (lt_of_lt_of_le hc (le_base_pw le_one_two)) (le_refl N) yes
  exact .botE _ (miss.impE ((res_binomial hp ha le_one_two (le_refl N) hc).eqSymm.eqTrans test))

private def row (p c j : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift j + one)) ⟶
    app PacketPolynomial.divides (five (Syn.shift p) (Syn.shift j + one) (var 0)
      (Syn.shift (two : PTm n)) (Syn.shift c)) ≐ zero)

private theorem check_row (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] lt c p)
    (h : Γ ⊢[PRAAx] noRoot p c) {j : PTm n} (hj : Γ ⊢[PRAAx] lt j (monus two one)) :
    Γ ⊢[PRAAx] row p c j := by
  have d : Γ ⊢[PRAAx] j + one ≐ one := by
    have b := lt_congr (.eqRefl _) ((succ_monus_succ one zero).eqTrans (monus_zero _)) hj
    have e : Γ ⊢[PRAAx] j + one ≐ succ j := (add_succ j zero).eqTrans (congrSucc (add_zero j))
    exact le_antisymm (le_congr e.eqSymm (.eqRefl _) b) (le_add_left _ _)
  unfold row
  ipra_enter [ha] with [hp,hc,h,d] using [subst_noRoot, subst_app5]
  ipra_rw [d] at ha
  exact (five_congr₁ PacketPolynomial.divides d).eqTrans
    (no_linear_divisor hp hc h (lt_congr (.eqRefl _) (pw_one _) ha))

theorem quadratic_irreducible (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] lt c p)
    (h : Γ ⊢[PRAAx] noRoot p c) :
    Γ ⊢[PRAAx] monicIrreducibleBit p two c ≐ one := by
  have tests : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus two one)) ⟶
      row (Syn.shift p) (Syn.shift c) (var 0)) := by
    ipra_enter [hj] with [hp,hc,h] using [subst_noRoot]
    exact check_row hp hc h hj
  refine monic_irreducible_word_of_no_proper_divisor p two c le_one_two ?_
  simpa [Syn.shift, two, one, show (num 1 : PTm (n+1+1)) = succ zero from rfl] using (tests.allOpen.wk.impE .hyp0).allOpen.wk.impE .hyp0

#print axioms noRoot_mod
#print axioms no_linear_divisor
#print axioms quadratic_irreducible

end LeanProofs.IPRA.Algebra.PolynomialWords
