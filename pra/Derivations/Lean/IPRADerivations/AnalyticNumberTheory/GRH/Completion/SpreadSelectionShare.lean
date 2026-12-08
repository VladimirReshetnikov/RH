import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionCount

/-!
# The spread property in the literal form of the source proof

`SpreadSelectionCount.spreadDecay` is the conclusion of the greedy step
`New.IsSpread.exists_codim_le`. This module starts one step earlier, from the definition
`New.IsSpread` itself. For a subspace `F` of the target with share `α = dim F / dim`, a spread
family with error `η = 3 ε / 2` has a member `B` with
`dim B⁻¹(F) ≤ ((1 + α) / 2 + η) · dimR`, and `dim B⁻¹(F) = dim F + dimR - dim (F + range B)`
(`New.finrank_sup_range_add_finrank_comap`). With `F` the span of the first `k` selected
translates, `ρ(k) = dim F`, `ρ(k+1) = dim (F + range B)` and `ε = 1 / (16 (E + 1))`, this reads

`ρ(k) + dimR - ρ(k+1) ≤ ((1 + ρ(k) / dim) / 2 + 3 / (32 (E + 1))) · dimR`,

and after multiplication by `32 (E + 1) · dim`, with `ρ(k+1)` moved to the right,

`32 (E+1) · dim · (ρ(k) + dimR) ≤ 32 (E+1) · dim · ρ(k+1) + (16 (E+1) (dim + ρ(k)) + 3 dim) · dimR`.

* `gain_of_share`: for arbitrary terms, this inequality at `(r, r')` and `E1 · r < E · dim` with
  `E + 1 ≤ E1` give `5 · dim · r + 2 · dimR · dim ≤ 5 · dim · r' + 2 · dimR · r`. This is the
  estimate `(1 + α) / 2 + 3 ε / 2 ≤ 1 - (2/5) (1 - α)` for `16 ε < 1 - α` of the source proof.
* `spreadShare ρ K E dim dimR x`: the displayed inequality for every `k < K` at which the rank
  fraction `E / (E + 1)` is not reached.
* `spread_decay_of_share`: `spreadShare` gives `spreadDecay`.

Not proved here: `spreadShare`. It is the statement `New.Data.isSpread_goodPoincare`, restricted to
the ramified source by `New.IsSpread.domRestrict`, read on the ranks of the selected family.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionShare

open_ipra
open SpreadSelectionDecay (spreadGain)
open SpreadSelectionCount (spreadDecay)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One step: the cleared spread inequality below the rank fraction gives the gain of the greedy
step with the constants `5` and `2`. -/
theorem gain_of_share (E E1 dim dimR r r' : PTm n)
    (hE : Γ ⊢[PRAAx] le (E + one) E1)
    (below : Γ ⊢[PRAAx] lt (E1 * r) (E * dim))
    (share : Γ ⊢[PRAAx] le (num 32 * E1 * dim * (r + dimR))
      (num 32 * E1 * dim * r' + (num 16 * E1 * (dim + r) + num 3 * dim) * dimR)) :
    Γ ⊢[PRAAx] le (num 5 * dim * r + two * dimR * dim) (num 5 * dim * r' + two * dimR * r) := by
  have positive : Γ ⊢[PRAAx] le one (num 32 * E1) := by
    ipra_le 31 * 𝔞 E1 + sl hE + 𝔞 E
  have scaled : Γ ⊢[PRAAx] le ((num 32 * E1) * (num 5 * dim * r + two * dimR * dim))
      ((num 32 * E1) * (num 5 * dim * r' + two * dimR * r)) := by
    ipra_le 5 * sl share + 𝔞 dimR * (16 * (sl below + 𝔞 dim * sl hE) + 𝔞 dim + 16)
  exact Common.mul_cancel_le positive scaled

/-- **The spread property on the rank sequence, in the form of `New.IsSpread`.** For every
`k < K` with `(E + 1) · ρ(k) < E · dim`:
`32 (E+1) · dim · (ρ(k) + dimR) ≤ 32 (E+1) · dim · ρ(k+1) + (16 (E+1) (dim + ρ(k)) + 3 dim) · dimR`.
This is `dim B⁻¹(F) ≤ ((1 + α) / 2 + 3 ε / 2) · dimR` for the span `F` of the first `k` selected
translates, the selected map `B`, `α = ρ(k) / dim` and `ε = 1 / (16 (E + 1))`; the source proof
obtains it from `New.Data.isSpread_goodPoincare` and `New.IsSpread.domRestrict`. -/
def spreadShare (ρ : PTm 2) (K E dim dimR x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    (lt ((Syn.shift E + one) * inst2 ρ (var 0) (Syn.shift x)) (Syn.shift E * Syn.shift dim) ⟶
      le (num 32 * (Syn.shift E + one) * Syn.shift dim *
          (inst2 ρ (var 0) (Syn.shift x) + Syn.shift dimR))
        (num 32 * (Syn.shift E + one) * Syn.shift dim * inst2 ρ (succ (var 0)) (Syn.shift x) +
          (num 16 * (Syn.shift E + one) * (Syn.shift dim + inst2 ρ (var 0) (Syn.shift x)) +
            num 3 * Syn.shift dim) * Syn.shift dimR)))

/-- The spread property in the form of `New.IsSpread` gives the decay inequality of the greedy
step. -/
theorem spread_decay_of_share (ρ : PTm 2) (K E dim dimR x : PTm n)
    (share : Γ ⊢[PRAAx] spreadShare ρ K E dim dimR x) :
    Γ ⊢[PRAAx] spreadDecay ρ K E dim dimR x := by
  have e1 : Syn.shift (num 5 * dim) = num 5 * Syn.shift dim := by
    simp only [Syn.shift, PTm.subst_mul, PTm.subst_num]
  have e2 : Syn.shift (two * dimR) = two * Syn.shift dimR := by
    simp only [Syn.shift, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
  have e3 : Syn.shift (E + one) = Syn.shift E + one := by
    simp only [Syn.shift, PTm.subst_add, PTm.subst_succ, PTm.subst_zero]
  unfold spreadDecay spreadGain
  rw [e1, e2, e3]
  refine .allI (.impI (.impI ?_))
  let r : PTm (n+1) := inst2 ρ (var 0) (Syn.shift x)
  let r' : PTm (n+1) := inst2 ρ (succ (var 0)) (Syn.shift x)
  let Δ : List (Fm PTm (n+1)) :=
    lt ((Syn.shift E + one) * r) (Syn.shift E * Syn.shift dim) ::
      lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  have below : Δ ⊢[PRAAx] lt ((Syn.shift E + one) * r) (Syn.shift E * Syn.shift dim) := Prf.hyp0
  have hk : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := Prf.hyp1
  have sh : Δ ⊢[PRAAx] le (num 32 * (Syn.shift E + one) * Syn.shift dim * (r + Syn.shift dimR))
      (num 32 * (Syn.shift E + one) * Syn.shift dim * r' +
        (num 16 * (Syn.shift E + one) * (Syn.shift dim + r) + num 3 * Syn.shift dim) *
          Syn.shift dimR) :=
    ((show Δ ⊢[PRAAx] _ from share.allOpen.wk.wk).impE hk).impE below
  exact gain_of_share (Syn.shift E) (Syn.shift E + one) (Syn.shift dim) (Syn.shift dimR) r r'
    (le_refl (Syn.shift E + one)) below sh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionShare
