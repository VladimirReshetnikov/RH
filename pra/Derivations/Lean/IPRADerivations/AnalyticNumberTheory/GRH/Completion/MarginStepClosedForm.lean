import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepPropagation

/-!
# The margin program in closed form

With the constants of `MarginStepPropagation` (start margin `m/D`, one-sided bound `Gn/Gd ≤ 1`, cap
`M` on the radius `1/Dc`, step `|h| ≤ A/E`) the margin after `i` steps is

    `margin(i) = (m/D)·(1 − Gn/Gd)^i − i·8·Dc²·M·(A/E)²`,

as the pair of natural numbers

    `marginNum(i) = m·((Gd − Gn)·E²)^i·E² ∸ i·(8·Dc²·M·A²)·D·(Gd·E²)^i`,
    `marginDen(i) = D·(Gd·E²)^i·E²`

(`∸` the truncated difference: a margin that has been spent is the empty statement `|·| ≥ 0`).

* `closed_decay`: the arithmetic of one step, for arbitrary terms in place of the powers;
* `closed_decay_stage`: the programs `closedNum`, `closedDen` satisfy
  `MarginStepPropagation.decayStage` at every index, with no hypothesis on the index;
* `closed_start`: `|S(c(0, x))| ≥ m/D` is the margin at `i = 0`;
* `margin_propagation_closed`: for a table `S(x)`, mesh points `c(i, x)` with
  `c(i+1, x) = c(i, x) − h`, canonical, with the cap at every `i < N` (`meshSchema`), the start
  `|S(c(0, x))| ≥ m/D`, and the one-sided bounds `Re (h·S'/S)(c(i, x)) ≤ Gn/Gd` for `i < N`, each
  under the margins at all `j ≤ i` (`MarginStepPropagation.logSchema`):

      `|S(x)(c(N, x))| ≥ marginNum(N)/marginDen(N)`.

All constants are programs of the datum `x` and do not depend on the index.

Not proved here (explicit hypotheses): as in `MarginStepPropagation`, without the recursion
inequality: the length of the table, `d ≥ 1`, positivity of `Dc`, `E`, `A`, `M`, `D`, `Gd`,
`Gn ≤ Gd`, `|h| ≤ A/E`, `2·Dc·A ≤ E`, the start, `meshSchema` and `logSchema`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepClosedForm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)
open JoinNoGoOrder (lower_mono)
open MarginStepInduction (marginAt)
open MarginStepPropagation (lift lift_at tableValue table_value_at meshStage decayStage stageSchema
  logSchema margin_propagation_last)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The arithmetic of one step -/

theorem le_monus_of_add_le {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a + c) b) :
    Γ ⊢[PRAAx] le a (monus b c) :=
  le_of_eq_add (d := monus b (a + c))
    (Common.monus_of_eq ((eq_add_of_le h).eqTrans (by ipra_ring)))

/-- The numerator after one more step is at most the numerator produced by the margin step.
`P`, `U` stand for `(Gd·K)^i`, `(g·K)^i` and `P'`, `U'` for the next powers. -/
theorem closed_decay_core (m D g Gn Gd K ρ i P U P' U' : PTm n)
    (hG : Γ ⊢[PRAAx] Gd ≐ Gn + g) (hP : Γ ⊢[PRAAx] P' ≐ P*(Gd*K))
    (hQ : Γ ⊢[PRAAx] U' ≐ U*(g*K)) :
    Γ ⊢[PRAAx] le (monus (m*U'*K) (succ i*ρ*D*P'))
      (monus (monus (m*U*K) (i*ρ*D*P) * g * K) (ρ*((D*P*K)*Gd))) := by
  refine .orE (le_total (m*U'*K) (succ i*ρ*D*P')) ?_ ?_
  · have h0 : (le (m*U'*K) (succ i*ρ*D*P') :: Γ) ⊢[PRAAx]
        monus (m*U'*K) (succ i*ρ*D*P') ≐ zero := Prf.hyp0
    exact le_congr h0.eqSymm (.eqRefl _) (zero_le _)
  · have hle : (le (succ i*ρ*D*P') (m*U'*K) :: Γ) ⊢[PRAAx] le (succ i*ρ*D*P') (m*U'*K) :=
      Prf.hyp0
    refine le_monus_of_add_le ?_
    have h2 : (le (succ i*ρ*D*P') (m*U'*K) :: Γ) ⊢[PRAAx]
        le (m*U*K) (i*ρ*D*P + monus (m*U*K) (i*ρ*D*P)) := Common.le_add_monus _ _
    have eX := natEq (eq_add_of_le hle)
    have eG := natEq (hG.wk (ψ := le (succ i*ρ*D*P') (m*U'*K)))
    have eP := natEq (hP.wk (ψ := le (succ i*ρ*D*P') (m*U'*K)))
    have eQ := natEq (hQ.wk (ψ := le (succ i*ρ*D*P') (m*U'*K)))
    ipra_le (Groth.ι (IPRA.Q.mk _ g) * Groth.ι (IPRA.Q.mk _ K)) * sl h2 +
        Groth.ι (IPRA.Q.mk _ i) * Groth.ι (IPRA.Q.mk _ ρ) * Groth.ι (IPRA.Q.mk _ D) * Groth.ι (IPRA.Q.mk _ P) *
          Groth.ι (IPRA.Q.mk _ K) * Groth.ι (IPRA.Q.mk _ Gn)
      with eX - (Groth.ι (IPRA.Q.mk _ m) * Groth.ι (IPRA.Q.mk _ K)) * eQ +
        ((Groth.ι (IPRA.Q.mk _ i) + 1) * Groth.ι (IPRA.Q.mk _ ρ) * Groth.ι (IPRA.Q.mk _ D)) * eP +
        (Groth.ι (IPRA.Q.mk _ i) * Groth.ι (IPRA.Q.mk _ ρ) * Groth.ι (IPRA.Q.mk _ D) * Groth.ι (IPRA.Q.mk _ P) *
          Groth.ι (IPRA.Q.mk _ K)) * eG

/-- **The recursion inequality of the closed form**, cleared of denominators. -/
theorem closed_decay (m D g Gn Gd K ρ i P U P' U' : PTm n)
    (hG : Γ ⊢[PRAAx] Gd ≐ Gn + g) (hP : Γ ⊢[PRAAx] P' ≐ P*(Gd*K))
    (hQ : Γ ⊢[PRAAx] U' ≐ U*(g*K)) :
    Γ ⊢[PRAAx] le (monus (m*U'*K) (succ i*ρ*D*P') * ((D*P*K)*Gd*K))
      (monus (monus (m*U*K) (i*ρ*D*P) * g * K) (ρ*((D*P*K)*Gd)) * (D*P'*K)) :=
  le_congr
    (congrMul (.eqRefl _)
      ((congrMul (congrMul (.eqRefl D) hP) (.eqRefl K)).eqTrans (by ipra_ring)))
    (.eqRefl _)
    (Common.mul_le_mul (closed_decay_core m D g Gn Gd K ρ i P U P' U' hG hP hQ)
      (le_refl (D*P'*K)))

/-! ### The programs -/

/-- `m·((Gd − Gn)·E²)^i·E² ∸ i·(8·Dc²·M·A²)·D·(Gd·E²)^i`. -/
def marginNum (m D Gn Gd Dc A E M i : PTm n) : PTm n :=
  monus (m * pw (monus Gd Gn * (E*E)) i * (E*E))
    (i * (num 8*(Dc*Dc*M)*(A*A)) * D * pw (Gd*(E*E)) i)
ipra_subst marginNum [subst_ap2]

/-- `D·(Gd·E²)^i·E²`. -/
def marginDen (D Gd E i : PTm n) : PTm n := D * pw (Gd*(E*E)) i * (E*E)
ipra_subst marginDen [subst_ap2]

/-- The numerator in the variables `(index, datum)`. -/
def closedNum (m D Gn Gd Dc A E M : PTm 1) : PTm 2 :=
  marginNum (lift m) (lift D) (lift Gn) (lift Gd) (lift Dc) (lift A) (lift E) (lift M) (var 0)

/-- The denominator in the variables `(index, datum)`. -/
def closedDen (D Gd E : PTm 1) : PTm 2 := marginDen (lift D) (lift Gd) (lift E) (var 0)

theorem lift_subst (t : PTm 1) (i x : PTm n) : Syn.subst ![i, x] (lift t) = inst1 t x :=
  lift_at t i x

theorem closed_num_at (m D Gn Gd Dc A E M : PTm 1) (i x : PTm n) :
    inst2 (closedNum m D Gn Gd Dc A E M) i x =
      marginNum (inst1 m x) (inst1 D x) (inst1 Gn x) (inst1 Gd x) (inst1 Dc x) (inst1 A x)
        (inst1 E x) (inst1 M x) i := by
  simp only [closedNum, inst2, subst_marginNum, lift_subst, Syn.subst_var, Matrix.cons_val_zero]

theorem closed_den_at (D Gd E : PTm 1) (i x : PTm n) :
    inst2 (closedDen D Gd E) i x = marginDen (inst1 D x) (inst1 Gd x) (inst1 E x) i := by
  simp only [closedDen, inst2, subst_marginDen, lift_subst, Syn.subst_var, Matrix.cons_val_zero]

theorem margin_den_positive (D Gd E i : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hGd : Γ ⊢[PRAAx] le one Gd) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le one (marginDen D Gd E i) :=
  Common.one_le_mul _ _
    (Common.one_le_mul _ _ hD
      (pw_one_le (Common.one_le_mul _ _ hGd (Common.one_le_mul _ _ hE hE)) i))
    (Common.one_le_mul _ _ hE hE)

/-- **The closed form satisfies the recursion inequality** at every index. -/
theorem closed_decay_stage (m D Gn Gd Dc A E M : PTm 1) (i x : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hE : Γ ⊢[PRAAx] le one (inst1 E x)) (hG : Γ ⊢[PRAAx] le (inst1 Gn x) (inst1 Gd x)) :
    Γ ⊢[PRAAx] decayStage (closedNum m D Gn Gd Dc A E M) (closedDen D Gd E) (inst1 Dc x)
      (inst1 A x) (inst1 E x) (inst1 M x) (inst1 Gn x) (inst1 Gd x) i x := by
  unfold decayStage
  rw [closed_num_at, closed_num_at, closed_den_at, closed_den_at]
  refine .andI (margin_den_positive _ _ _ i hD hGd hE)
    (.andI (margin_den_positive _ _ _ (succ i) hD hGd hE) ?_)
  exact closed_decay (inst1 m x) (inst1 D x) (monus (inst1 Gd x) (inst1 Gn x)) (inst1 Gn x)
    (inst1 Gd x) (inst1 E x*inst1 E x) (num 8*(inst1 Dc x*inst1 Dc x*inst1 M x)*(inst1 A x*inst1 A x))
    i _ _ _ _ (eq_add_of_le hG) (pw_succ _ i) (pw_succ _ i)

/-- The margin `m/D` at the first point is the margin of the closed form at `i = 0`. -/
theorem closed_start (S : PTm 1) (c : PTm 2) (m D Gn Gd Dc A E M : PTm 1) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (start : Γ ⊢[PRAAx] lower (evaluate (inst1 S x) (inst2 c zero x)) (inst1 m x) (inst1 D x)) :
    Γ ⊢[PRAAx] marginAt (tableValue S c) (closedNum m D Gn Gd Dc A E M) (closedDen D Gd E)
      zero x := by
  unfold marginAt
  rw [table_value_at, closed_num_at, closed_den_at]
  refine lower_mono _ _ _ _ _ hD (margin_den_positive _ _ _ zero hD hGd hE) start ?_
  unfold marginNum marginDen
  have p1 := pw_zero (Γ := Γ) (monus (inst1 Gd x) (inst1 Gn x) * (inst1 E x*inst1 E x))
  have p2 := pw_zero (Γ := Γ) (inst1 Gd x * (inst1 E x*inst1 E x))
  exact le_congr (.eqRefl _)
    ((congrMul (congrMul (congrMul (.eqRefl (inst1 m x)) p1) (.eqRefl _)) (.eqRefl (inst1 D x))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] inst1 m x * one * (inst1 E x*inst1 E x) * inst1 D x ≐
          inst1 m x * (inst1 D x * one * (inst1 E x*inst1 E x))).eqTrans
        (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) p2.eqSymm) (.eqRefl _)))))
    (Common.mul_le_mul (Common.monus_le_self _ _) (le_refl (inst1 D x)))

/-! ### The propagation with the closed form -/

/-- The step equation, the canonical point and the cap at every `i < N`. -/
def meshSchema (S : PTm 1) (c : PTm 2) (h Dc M N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    meshStage S c (Syn.shift h) (Syn.shift Dc) (Syn.shift M) (var 0) (Syn.shift x))
ipra_subst meshSchema [Syn.subst_shift, Syn.shift_subst]

theorem mesh_at (S : PTm 1) (c : PTm 2) (h Dc M N x i : PTm n)
    (H : Γ ⊢[PRAAx] meshSchema S c h Dc M N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] meshStage S c h Dc M i x := by
  ipra_elim H at i with [hi] using [meshSchema]

theorem closed_stage_schema (S : PTm 1) (c : PTm 2) (m D Gn Gd Dc A E M : PTm 1)
    (h N x : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hE : Γ ⊢[PRAAx] le one (inst1 E x)) (hG : Γ ⊢[PRAAx] le (inst1 Gn x) (inst1 Gd x))
    (mesh : Γ ⊢[PRAAx] meshSchema S c h (inst1 Dc x) (inst1 M x) N x) :
    Γ ⊢[PRAAx] stageSchema S c (closedNum m D Gn Gd Dc A E M) (closedDen D Gd E) h (inst1 Dc x)
      (inst1 A x) (inst1 E x) (inst1 M x) (inst1 Gn x) (inst1 Gd x) N x := by
  unfold stageSchema
  ipra_enter [hlt] with [hD, hGd, hE, hG, mesh]
  exact .andI (mesh_at S c _ _ _ _ _ (var 0) mesh hlt)
    (closed_decay_stage m D Gn Gd Dc A E M (var 0) _ hD hGd hE hG)

/-- **Margin propagation with the closed form.**
`|S(x)(c(N, x))| ≥ (m/D)·(1 − Gn/Gd)^N − N·8·Dc²·M·(A/E)²`, as `marginNum(N)/marginDen(N)`. -/
theorem margin_propagation_closed (S : PTm 1) (c : PTm 2) (m D Gn Gd Dc A E M : PTm 1)
    (d h N x : PTm n)
    (hS : Γ ⊢[PRAAx] length (inst1 S x) ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x)) (hM : Γ ⊢[PRAAx] le one (inst1 M x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le (inst1 Gn x) (inst1 Gd x))
    (start : Γ ⊢[PRAAx] lower (evaluate (inst1 S x) (inst2 c zero x)) (inst1 m x) (inst1 D x))
    (mesh : Γ ⊢[PRAAx] meshSchema S c h (inst1 Dc x) (inst1 M x) N x)
    (logs : Γ ⊢[PRAAx] logSchema S c (closedNum m D Gn Gd Dc A E M) (closedDen D Gd E) h
      (inst1 Gn x) (inst1 Gd x) N x) :
    Γ ⊢[PRAAx] lower (evaluate (inst1 S x) (inst2 c N x))
      (marginNum (inst1 m x) (inst1 D x) (inst1 Gn x) (inst1 Gd x) (inst1 Dc x) (inst1 A x)
        (inst1 E x) (inst1 M x) N)
      (marginDen (inst1 D x) (inst1 Gd x) (inst1 E x) N) := by
  have r := margin_propagation_last S c (closedNum m D Gn Gd Dc A E M) (closedDen D Gd E) d h
    (inst1 Dc x) (inst1 A x) (inst1 E x) (inst1 M x) (inst1 Gn x) (inst1 Gd x) N x hS hd hDc hE hA
    hM hh hhalf hGd hG (closed_start S c m D Gn Gd Dc A E M x hD hGd hE start)
    (closed_stage_schema S c m D Gn Gd Dc A E M h N x hD hGd hE hG mesh) logs
  rw [closed_num_at, closed_den_at] at r
  exact r

#print axioms closed_decay
#print axioms closed_decay_stage
#print axioms margin_propagation_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepClosedForm
