import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTable
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.QuadraticCharacterWindows

/-!
# Unit factors in quadratic and twisted evaluation

The regularized evaluator requires zero mean after weighting each term
by the indicator of units. Both parts of the quadratic character already
carry this factor. For the principal twist, a nonzero term must be a
unit modulo both factors and hence modulo their product.

Thus `unit_absorb` reduces the weighted identities `quad_hz` and `twist_hz`
to `quad_orth` and `twist_mean`. The latter follows from the CRT product
formula in `QuadraticCharacterWindows`. The two evaluations acquire the
same additive term, which cancels in the signed difference.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: absorbing the unit weight -/

/-- Target 1: if `χ(c, t) = S(c, q) · χ(c, t)` for all `c < q`, then
`Σ_{c<q} S(c, q) χ(c, t) = Σ_{c<q} χ(c, t)`. -/
theorem unit_absorb (χ : PTm 2) {q t : PTm k}
    (hu : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 χ (var 0) (Syn.shift t) ≐ inst2 gaUnitB (var 0) (Syn.shift q) * inst2 χ (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB χ)) q (pairT q t) ≐ ap2 (sumF χ) q t := by
  refine sum_congr_bounded (gaEvB gaUnitB χ) χ (pairT q t) t q (.allI (.impI ?_))
  rw [shift_pairT]
  exact (gev_ev_at gaUnitB χ (var 0) (Syn.shift q) (Syn.shift t)).eqTrans
    (Prf.impE hu.allOpen.wk Prf.hyp0).eqSymm

/-! ## Target 2: the quadratic character carries its unit factor -/

/-- `χp(c) = S(c, p) · χp(c)`: `χp = [gcd(c, p) = 1] · rb p c` and the bit is idempotent. -/
theorem mzb_quadP_unit (c p : PTm k) :
    Γ ⊢[PRAAx] inst2 quadP c p ≐ inst2 gaUnitB c p * inst2 quadP c p := by
  rw [inst2_quadP]
  exact et_absorb_bit (.eqRefl _) (et_unit_at c p)

/-- `χm(c) = S(c, p) · χm(c)`. -/
theorem mzb_quadM_unit (c p : PTm k) :
    Γ ⊢[PRAAx] inst2 quadM c p ≐ inst2 gaUnitB c p * inst2 quadM c p := by
  rw [inst2_quadM]
  exact et_absorb_bit (.eqRefl _) (et_unit_at c p)

/-- Target 2, positive part, in the shape of `unit_absorb`'s hypothesis (`q = t = p`). -/
theorem quad_unit_factorP (p : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      (inst2 quadP (var 0) (Syn.shift p) ≐
        inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadP (var 0) (Syn.shift p))) :=
  .allI (.impI (mzb_quadP_unit (var 0) (Syn.shift p)))

/-- Target 2, negative part. -/
theorem quad_unit_factorM (p : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      (inst2 quadM (var 0) (Syn.shift p) ≐
        inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadM (var 0) (Syn.shift p))) :=
  .allI (.impI (mzb_quadM_unit (var 0) (Syn.shift p)))

/-- Target 2: both parts. -/
theorem quad_unit_factor (p : PTm k) :
    Γ ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift p) ⟶
        (inst2 quadP (var 0) (Syn.shift p) ≐
          inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadP (var 0) (Syn.shift p)))) ⋏
      (Fm.all (lt (var 0) (Syn.shift p) ⟶
        (inst2 quadM (var 0) (Syn.shift p) ≐
          inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadM (var 0) (Syn.shift p)))) :=
  .andI (quad_unit_factorP p) (quad_unit_factorM p)

/-! ## Target 3: the weighted orthogonality of the quadratic character -/

/-- Target 3: `Σ_{c<p} S(c) χp(c) = Σ_{c<p} S(c) χm(c)` for an odd prime `p`. -/
theorem quad_hz {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadP)) p (pairT p p) ≐
      ap2 (sumF (gaEvB gaUnitB quadM)) p (pairT p p) :=
  (unit_absorb quadP (quad_unit_factorP p)).eqTrans
    ((quad_orth hp hodd).eqTrans (unit_absorb quadM (quad_unit_factorM p)).eqSymm)

/-! ## Target 6, quadratic part: the evaluator at the quadratic character -/

/-- Target 6 (quadratic character modulo an odd prime `p`, `q = t = p`): the eigenvalue of the regularized
vector is `b p φ(p)` times the evaluation of the table, plus the common constant `K`. -/
theorem reg_eval_quad (W : PTm 2) {N p y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * evP (tabB W) (zero : PTm 2) quadP quadM p (tabPar N p y) p + regK W quadP N p y a b p) ⋏
      (evM (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * evM (tabB W) (zero : PTm 2) quadP quadM p (tabPar N p y) p + regK W quadP N p y a b p) :=
  reg_eval_mean_zero W quadP quadM (N := N) (y := y) (a := a) (b := b) (quad_hz hp hodd)

private theorem reg_series_mean_zero (W χp χm : PTm 2) {N q y a b t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hz : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t) ≐
      ap2 (sumF (gaEvB gaUnitB χm)) q (pairT q t)) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) χp χm q (regPar N q y a b) t ≐
        regKt q b * ap2 (sumF (tabSerB W χp)) N (pairT q (pairT y t)) + regK W χp N q y a b t) ⋏
      (evM (regPB W) (regMB W) χp χm q (regPar N q y a b) t ≐
        regKt q b * ap2 (sumF (tabSerB W χm)) N (pairT q (pairT y t)) + regK W χp N q y a b t) := by
  have r := reg_eval_mean_zero W χp χm (N := N) (y := y) (a := a) (b := b) hz
  have e := tab_eval W χp χm (N := N) (y := y) (t := t) hq
  exact .andI (r.andE₁.eqTrans (congrAdd (congrMul (.eqRefl _) e.andE₁) (.eqRefl _)))
    (r.andE₂.eqTrans (congrAdd (congrMul (.eqRefl _) e.andE₂) (.eqRefl _)))

/-- Target 6 with the table evaluated: `evP (Ũ⁺, Ũ⁻) = b p φ(p) · Σ_{n<N} [gcd(n+1, p) = 1] W(n+1, y) χp((n+1) mod p)
+ K`, and the same for `evM` with `χm`. -/
theorem reg_series_quad (W : PTm 2) {N p y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * ap2 (sumF (tabSerB W quadP)) N (pairT p (pairT y p)) + regK W quadP N p y a b p) ⋏
      (evM (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * ap2 (sumF (tabSerB W quadM)) N (pairT p (pairT y p)) + regK W quadP N p y a b p) :=
  reg_series_mean_zero W quadP quadM (rcc_prime_one_le hp) (quad_hz hp hodd)

/-! ## Target 4: unit factors of the twisted character -/

/-- A value that vanishes unless `gcd(c, q) = 1` is absorbed by `S(c, q)`. -/
theorem mzb_absorb_of {T c q : PTm k} (h : Γ ⊢[PRAAx] (T ≐ zero) ⋎ (gcd c q ≐ succ zero)) :
    Γ ⊢[PRAAx] T ≐ inst2 gaUnitB c q * T := by
  refine .orE h ?_ ?_
  · have h0 : ((T ≐ zero) :: Γ) ⊢[PRAAx] T ≐ zero := Prf.hyp0
    exact h0.eqTrans (mul_eq_zero_of_right (a := inst2 gaUnitB c q) h0).eqSymm
  · have h1 : ((gcd c q ≐ succ zero) :: Γ) ⊢[PRAAx] inst2 gaUnitB c q ≐ succ zero :=
      (et_unit_at c q).eqTrans (eqb_of_eq Prf.hyp0)
    exact ((congrMul h1 (.eqRefl T)).eqTrans (one_mul T)).eqSymm

/-- `F(c mod d, d) · prinP(c mod Q, Q)` is `0` or `gcd(c, d Q) = 1`, when `F` carries its unit factor
modulo `d` and `d, Q ≥ 1`. -/
theorem mzb_gate (F : PTm 2) {c d Q : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hF : Γ ⊢[PRAAx] inst2 F (rem c d) d ≐ inst2 gaUnitB (rem c d) d * inst2 F (rem c d) d) :
    Γ ⊢[PRAAx] (inst2 F (rem c d) d * inst2 prinP (rem c Q) Q ≐ zero) ⋎ (gcd c (d * Q) ≐ succ zero) := by
  have e := rcc_principal_factor hd hQ
    (hF.eqTrans (congrMul (et_unit_at (rem c d) d) (.eqRefl _)))
  refine .orE (Common.eqb_zero_or_one (gcd c (d * Q)) one) ?_ ?_
  · exact .orI₁ (e.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  · exact .orI₂ (Common.eq_of_eqb Prf.hyp0)

private theorem mzb_twisted_part_unit (F : PTm 2) {T c d Q : PTm k}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (e : Γ ⊢[PRAAx] T ≐ inst2 F (rem c d) d * inst2 prinP (rem c Q) Q)
    (hF : Γ ⊢[PRAAx] inst2 F (rem c d) d ≐ inst2 gaUnitB (rem c d) d * inst2 F (rem c d) d) :
    Γ ⊢[PRAAx] T ≐ inst2 gaUnitB c (d * Q) * T :=
  et_absorb_bit (e.eqTrans (rcc_principal_factor hd hQ
    (hF.eqTrans (congrMul (et_unit_at (rem c d) d) (.eqRefl _))))) (et_unit_at c (d * Q))

/-- `twistP(c) = S(c, d Q) · twistP(c)` for `d, Q ≥ 1`. -/
theorem mzb_twistP_unit {c d Q : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐
      inst2 gaUnitB c (d * Q) * inst2 quadTwistP c (quadTwistPar d Q) :=
  mzb_twisted_part_unit quadP hd hQ (mzb_twistP_at c d Q) (mzb_quadP_unit (rem c d) d)

/-- `twistM(c) = S(c, d Q) · twistM(c)` for `d, Q ≥ 1`. -/
theorem mzb_twistM_unit {c d Q : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐
      inst2 gaUnitB c (d * Q) * inst2 quadTwistM c (quadTwistPar d Q) :=
  mzb_twisted_part_unit quadM hd hQ (mzb_twistM_at c d Q) (mzb_quadM_unit (rem c d) d)

/-- Target 4(a), positive part, in the shape of `unit_absorb`'s hypothesis (`q = d Q`, `t = quadTwistPar d Q`). -/
theorem twist_unit_factorP {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
      (inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)) ≐
        inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)))) := by
  refine .allI (.impI ?_)
  simp only [rcc_shift_mul, mzb_sh_par]
  exact mzb_twistP_unit (Common.pos_shift (prime_eq_succ_pred hp)).wk (Common.pos_shift (Common.pos_of_one_le hQ)).wk

/-- Target 4(a), negative part. -/
theorem twist_unit_factorM {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
      (inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)) ≐
        inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)))) := by
  refine .allI (.impI ?_)
  simp only [rcc_shift_mul, mzb_sh_par]
  exact mzb_twistM_unit (Common.pos_shift (prime_eq_succ_pred hp)).wk (Common.pos_shift (Common.pos_of_one_le hQ)).wk

/-- Target 4(a): both parts. -/
theorem twist_unit_factor {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
        (inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)) ≐
          inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q))))) ⋏
      (Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
        (inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)) ≐
          inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q))))) :=
  .andI (twist_unit_factorP hp hQ) (twist_unit_factorM hp hQ)

/-! ## Target 5: the weighted orthogonality of the twisted character -/

/-- Target 5: `Σ_{c<dQ} S(c) twistP(c) = Σ_{c<dQ} S(c) twistM(c)` for an odd prime `d`, `Q ≥ 1`,
`gcd(Q, d) = 1`. -/
theorem twist_hz {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadTwistP)) (d * Q) (pairT (d * Q) (quadTwistPar d Q)) ≐
      ap2 (sumF (gaEvB gaUnitB quadTwistM)) (d * Q) (pairT (d * Q) (quadTwistPar d Q)) :=
  (unit_absorb quadTwistP (twist_unit_factorP hp hQ)).eqTrans
    ((twist_mean hp hodd hQ hc).eqTrans (unit_absorb quadTwistM (twist_unit_factorM hp hQ)).eqSymm)

/-! ## Target 6, twisted part: the evaluator at the twisted character -/

/-- Target 6 (twisted character, `q = d Q`, `t = quadTwistPar d Q`): the eigenvalue of the regularized vector
is `b (d Q) φ(d Q)` times the evaluation of the table, plus the common constant `K`. -/
theorem reg_eval_twist (W : PTm 2) {N d Q y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * evP (tabB W) (zero : PTm 2) quadTwistP quadTwistM (d * Q) (tabPar N (d * Q) y)
            (quadTwistPar d Q) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) ⋏
      (evM (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * evM (tabB W) (zero : PTm 2) quadTwistP quadTwistM (d * Q) (tabPar N (d * Q) y)
            (quadTwistPar d Q) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) :=
  reg_eval_mean_zero W quadTwistP quadTwistM (N := N) (y := y) (a := a) (b := b) (twist_hz hp hodd hQ hc)

/-- Target 6 with the table evaluated: the signed value of `Ũ` at the twisted character is
`b (d Q) φ(d Q)` times the truncated twisted series. -/
theorem reg_series_twist (W : PTm 2) {N d Q y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * ap2 (sumF (tabSerB W quadTwistP)) N (pairT (d * Q) (pairT y (quadTwistPar d Q))) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) ⋏
      (evM (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * ap2 (sumF (tabSerB W quadTwistM)) N (pairT (d * Q) (pairT y (quadTwistPar d Q))) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) :=
  reg_series_mean_zero W quadTwistP quadTwistM
    (rcc_one_le_mod (rcc_prime_one_le hp) hQ (.eqRefl (d * Q))) (twist_hz hp hodd hQ hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
