# Native scalar core: variants, reductions, and independence

Back to [ConciseIPRA README](README.md). See also the [Lean formalization](Lean/ConciseIPRA/README.md).

**Two rules can be weakened.** The Lean kernel (see
[Lean formalization](Lean/ConciseIPRA/README.md)) takes weaker forms of Tr and of DI
by progress as primitive, and proves that the derivable sequents are the same
(`iprf_iff_nprf`):

| Rule | Premises | Conclusion |
| --- | --- | --- |
| Tr, one term | `Γ ⊢ s = t`, `Γ ⊢ h(s) = u` | `Γ ⊢ u = h(t)` |
| QI, progress | `Γ, E(z) ⊢ E(S z)` with `z` fresh, `E` a literal equation | `Γ ⊢ Q_y E(y)` |

- *Transport in one term.* Transport has one term template `h` and a crossed
  conclusion. Reflexivity, symmetry, transitivity and congruence are each one
  application of the rule, with no side condition: reflexivity transports
  `I(0, t; u.u) = t` along itself. Transport in an equation template,
  `a(s) = b(s)` to `a(t) = b(t)`, is two applications, and transport never has
  to look inside a `Q` or a `D`: for a compound template it follows by
  induction on the template from QE, DE and DI by cases. This is the rule of
  [`one_context`](Artifacts/one_context/).
- *Direct closure.* Progress introduces the closure `Q_y E(y)` itself, with
  no existential witness and one bound variable fewer; the witnessed rule
  follows by QE and DI by cases. This is the proposal of
  [`direct_closure`](Artifacts/direct_closure/) and
  [`direct_closure_qprogress`](Artifacts/direct_closure_qprogress/).

- *No literal-zero source, for free.* The source `s` of a transport may be
  restricted to terms other than the literal `0`, and for the one-term rule
  this costs nothing (`oprf_iff_nprf`): a constant template reverses any
  equation in one step, because the major premise can be
  `I(0, 0; u.0) = 0`; a term provably zero is joined to the anchor
  `I(0, 0; u.0)` by one transport of `I(0, p; u.0) = p`; and transport along
  `0 = t` is transport along `t = 0` followed by transitivity. No induction,
  numerical case distinction or successor computation is used; the argument
  needs the first computation equation and the rule itself (class `OKernel`).
  This is the theorem of
  [`one_sided_transport`](Artifacts/one_sided_transport/), and it lets the
  source of an elimination select its major premise
  ([`source_dispatch`](Artifacts/source_dispatch/)).

- *One introduction rule.* The two introductions can be replaced by one,

      DI:  Γ, B(t, η) ⊢ B(t, S z)  with z fresh   ⟹   Γ ⊢ D_{x,y} B

  where `η` is `z` if `B` is a literal equation and `t` is the literal `0`,
  and `0` otherwise. That calculus has seven rules and derives the same
  sequents (`wprf_iff_nprf`). This is the idea of
  [`witness_rule`](Artifacts/witness_rule/); the case it removes, an equation
  by cases at the witness `0`, is recovered at the witness `I(0, 0; u. 0)`.

- *All together.* One-term transport at sources other than the literal `0`,
  with the single introduction, is a calculus of seven rules, `MPrf`: Hyp,
  the two computation equations, Tr, QE, DE and DI. It derives the same
  sequents as the calculus of the reports (`mprf_iff_iprf`), and full
  transport is recovered in it without induction.
- *Six rules, closed under substitution.* Eval and the diagonal introduction
  combine: hypothesis, reflexivity, Eval, QE, DE and the introduction whose
  mode is read off the diagonal shape. This calculus, `SPrf`, has no
  computation axiom, no template, no normalization and no test on a witness or
  on a transport source; it derives the same sequents as the kernel
  (`sprf_iff_nprf`) and is closed under substitution by a direct induction on
  derivations (`SPrf.subst`). None of the packages states this combination.
- *Five rules, with clauses in place of `Q`.* The formulas are equations and
  `D` only. A context is a list of clauses `[A; y.B(y)]`, read
  `A → ∀y B(y)`, an ordinary assumption `A` being `[0 = 0; v.A]`. The rules are
  Refl, Eval, Use (from `A` infer `B(t)` for a clause of the context), Elim
  (open `D_{x,y} B` at a fresh `b`, which adds the clause
  `[B(b,0); y.B(b,y)]`) and Intro. This calculus, `CPrf`, derives only
  `Q`-free formulas from `Q`-free clauses (`CPrf.qfree`), agrees with the
  kernel on `Q`-free sequents (`cprf_iff_nprf_of_qfree`), and derives the
  `Q`-free form of every native sequent, with `Q_y B` rewritten as `D_{x,y} B`
  with `x` unused (`cprf_iff_nprf`). This is the raw clause calculus of
  [`raw_clausal`](Artifacts/raw_clausal/) and its successors.
- *One body per context entry.* A clause needs no antecedent field. In
  `OBPrf` a context entry is one body `B(y)`, read `B(0) → ∀y B(y)`, which is
  the kernel formula `Q_y B`; Use infers `B(t)` from `B(0)`, Open adds the
  body `B(b, y)`, and the assumption of Intro is stored as the gate body
  `gate_v A`, the formula `A` with `sel(v, 0, ·)` on both sides of its
  equation. `obprf_iff_nprf : OBPrf (Γ.map gb) A ↔ NPrf Γ A` on `Q`-free
  sequents, `obprf_unQ_iff_nprf` in general, and `obprf_iff_cprf` against
  `CPrf` (`NativeOneBody`). An opened clause of `CPrf` is already one body,
  so the translation is literal except where an assumption is used. There
  the gate body gives `gate_1 A` by Use, and `A` follows by conversion along
  `sel(1, 0, s) = s` under the binders of `A`; conversion at a binder needs
  access one level down, so the two are proved together by induction on the
  number of binders (`OBPrf.conv`, `OBPrf.access`). No cut or weakening of
  `OBPrf` is used. This is the calculus of
  [`one_body`](Artifacts/one_body/).
- *Evaluation at the discharge.* The two cases of Eval and the elimination
  of `D` fuse into one rule. `E3Prf` has Use, Intro and Discharge: from
  `D_{x,y} B`, and from `E` and `F` under the clause of a fresh `b`, infer
  `ρ_E(F)` if `b` does not occur in it, where `ρ` is one evaluation step:
  `ρ_{s = t}(I(0, s; u.h) = r)` is `r = t`,
  `ρ_{I(c, a; u.h) = t}(I(S c, a; u.h) = r)` is `r = h[t/u]`, and `ρ_E(F)` is
  `F` otherwise. Its graph `Rho` is functional and total
  (`Rho.functional`, `Rho.total`). `e3prf_iff_vprf : E3Prf Γ A ↔ VPrf Γ A`
  on every clause context, hence `e3prf_iff_nprf_of_qfree` with the
  reflexivity clause (`NativeEvalDischarge`). An elimination is a discharge
  whose auxiliary formula is `D_{x,y} (0 = 0)`, which is compound and selects
  the identity; an Eval step is a discharge of that formula whose branches
  are its premises moved under the fresh variable, so the translation
  carries a renaming and an extension of the context through its induction.
  This is the raw calculus of
  [`evaluation_discharge`](Artifacts/evaluation_discharge/).
- *Five rules, closed under substitution.* The clause calculus with the
  diagonal introduction in place of the witness-tested one is `KPrf`: Refl,
  Eval, Use, Elim and Intro on Eq/D formulas with clause contexts. No rule
  inspects a witness, a transport source or a normal form, so it is closed
  under substitution by a direct induction (`KPrf.subst`); it agrees with the
  kernel on `Q`-free sequents (`kprf_iff_nprf_of_qfree`). None of the packages
  states this combination.
- *Four rule families.* If a clause may have no antecedent, reflexivity need
  not be a rule: every context contains the fixed clause `[; y. y = y]`, an
  ordinary assumption is `[; v.A]`, and Use takes the antecedents of a clause,
  none or one. With Eval, Elim and Intro this is `VPrf`; with the reflexivity
  clause in the context it derives what `CPrf` derives (`vprf_iff_cprf`,
  `vprf_iff_nprf_of_qfree`). This is the calculus of
  [`uniform_clauses`](Artifacts/uniform_clauses/).
- *One computation rule.* The zero computation `I(0, a; u.h) = a` can be
  moved from the rules into the syntax. Call a term zero-normal if no iterator
  in it has the literal `0` as its counter, and let every substitution of a
  rule be followed by the contraction of such iterators. The kernel without
  the zero computation rule, `NZPrf`, has seven rules, derives only
  zero-normal formulas from zero-normal hypotheses (`NZPrf.normal`), and
  derives the normal form of a sequent exactly when the kernel derives the
  sequent (`nzprf_iff_nprf`). Reflexivity then comes from successor
  computation: `I(S 0, t; u.u) = t` is an instance, because its right-hand
  side `I(0, t; u.u)` is contracted. This is the proposal of
  [`zero_normal`](Artifacts/zero_normal/); the normalization is part of the
  specification of the calculus.
- *No computation rule.* Both computations can be moved into the syntax.
  Every term has a full normal form, in which no iterator has a counter `0`
  or `S c`. The normalizer is defined by evaluation and needs no termination
  argument: `Tm.nbe t ρ` evaluates `t` in an environment of terms by
  structural recursion on `t`, and the iterator is evaluated by a recursion
  on the value of its counter, which unfolds a numeral prefix and leaves a
  neutral counter in place (`Tm.recV`); `Tm.full t` is the value in the
  identity environment. Its laws are four lemmas about evaluation (renaming
  of the target and of the source, substitution, composition), from which
  idempotence and the coherence of normalization with substitution follow
  (`Tm.full_subst_congr`, `NFm.full_subst_congr`); the kernel proves a term
  equal to its normal form (`NPrf.eqFull`). On full normal forms the two
  sides of each computation equation are the same term, so the kernel
  without either computation rule, with reflexivity in their place, derives
  the full normal form of a sequent exactly when the kernel derives the
  sequent (`FNPrf`, `fnprf_iff_nprf`). This is the kernel form of
  [`full_normalization`](Artifacts/full_normalization/) and
  [`computation_normal`](Artifacts/computation_normal/).
- *Six rules on full normal forms.* With no computation rule and one
  introduction whose mode is read off the matrix and the witness, the
  calculus is Hyp, Refl, Tr, QE, DE and that introduction (`F6Prf`,
  `f6prf_iff_nprf`). QI by progress is the introduction of `D_{x,y} E(y)` at
  the literal `0` followed by DE. DI by cases for an equation at a witness
  with the normal form `0` cannot be made at that witness, which selects
  progress, and on full normal forms no other term is provably `0`; it is
  made in two steps (`F6Prf.dIZero`): with `T(x) = sel(x, 0, 0)`, the formula
  `D_{x,y} B(T(x), y)` is introduced at the witness `1` in case mode, opened
  at a fresh `b`, and `D_{x,y} B` is introduced at the neutral witness
  `T(b)` from the opened closure. This is the calculus of
  [`full_normalization`](Artifacts/full_normalization/) and
  [`computation_normal`](Artifacts/computation_normal/).
- *Opening with an inferred witness.* On full normal forms the elimination
  of `D_{x,y} B` need not be told anything: it reads its witness off the
  matrix. If `B(b, 0)` is literally `0 = 0` and `B(b, 1)` is literally
  `b = r` at the fresh `b`, the closure is opened at `r`, and otherwise at `b`
  (`NFm.owit`). With this rule in place of DE the kernel on full normal forms
  is `FOPrf`, and it derives the full normal form of a sequent exactly when
  the kernel derives the sequent (`foprf_iff_nprf`). Soundness: the selected
  rows make the closure at `b` yield `b = r`, and the closure at `r` follows
  by transport (`NPrf.owitQ`). Completeness translates a kernel derivation
  under an arbitrary substitution, and at DE sends the fresh variable to the
  selected witness of the normalized matrix, whatever it is
  (`NPrf.toFO`); the test is not stable under substitution, and no case
  distinction on it is needed. This is the rule of
  [`inferred_witness`](Artifacts/inferred_witness/),
  [`deterministic_opening`](Artifacts/deterministic_opening/),
  [`first_instance`](Artifacts/first_instance/) and
  [`clause_discharge`](Artifacts/clause_discharge/), on the kernel.
- *Substitution for a variable only.* On full normal forms one equality rule
  suffices, with no template and no joining of two equations: from `x = t`,
  for a variable `x`, and `u = v` infer `v = u[t/x]` (`VSPrf`,
  `vsprf_iff_nprf`). Transport from `s = t` and `h(s) = u` to `u = h(t)` is
  recovered by a naming packet: the matrix
  `sel(y, 0, sel(P(y), x, h(x))) = sel(y, 0, sel(P(y), t, u))`, with `P` the
  parity iterator, has the rows `0 = 0`, `h(x) = u` and `x = t` at
  `y = 0, 1, 2` as full normal forms; `D` of it is introduced at the witness
  `s` by numerical cases on a parity, and opened at a fresh `b`, whose rows
  give `h(b) = u` and `b = t`, so that one substitution for `b` gives
  `u = h(t)` (`VSPrf.packet`). This is the rule of
  [`variable_substitution`](Artifacts/variable_substitution/). On raw terms the
  rows are not literal, and the nearest statement there is Param above. The
  source can be restricted to the newest variable (`V0Prf`,
  `v0prf_iff_nprf`).
- *Equality at the discharge of a witness.* On full normal forms one rule,
  Name, replaces both transport and DE: from `D_{x,y} B`, and from `b = t` and
  `F` in the context opened at a fresh `b`, infer `F[t/b]`, provided it does
  not mention `b`. With `t = b` it is DE. The kernel then has six rules, Hyp,
  Refl, Name, QE, DI by cases and QI by progress (`NMPrf`, `nmprf_iff_nprf`).
  The naming packet gives `b = t` and `h(b) = u` in the opened context, and
  Name exports `h(t) = u`: transport without the crossing
  (`NMPrf.packet`). At the template `x` with a reflexive equation that is
  symmetry, and the transport of the kernel follows. This is the rule of
  [`witness_discharge`](Artifacts/witness_discharge/).
- *Five rules.* On full normal forms the two reductions above combine: Name
  in place of transport and DE, and one introduction in place of DI by cases
  and QI by progress. The calculus is Hyp, Refl, Name, QE and that
  introduction (`N5Prf`, `n5prf_iff_nprf`, `n5prf_iff_pra`), with lists of
  formulas as contexts and `Q` in the language: no computation rule, no
  transport, and no separate elimination of `D`. Among the calculi proved
  here whose contexts are formulas it has the fewest rules; the clause
  calculi also have five (`CPrf`, `ZCPrf`) or four families (`VPrf`, `ZVPrf`),
  with clauses in their contexts. This combination is not taken from a
  package.
- *Three rule families.* With clauses in the contexts the five rules become
  three families. `WDPrf` has formulas built from equations and `D` over full
  normal forms, clauses with at most one antecedent, the fixed reflexivity
  clause `[; y. y = y]`, and the rules Use, Intro and Name; Name opens
  `D_{x,y} B` by adding the clause `[B(b, 0); y.B(b, y)]`. There is no `Q`, no
  computation rule, no transport, no reflexivity rule and no separate
  elimination of `D`. `wdprf_iff_nprf` proves that the kernel derives a
  sequent exactly when `WDPrf` derives the full normal form of its `Q`-free
  form from the reflexivity clause and the corresponding assumptions, and
  `wdprf_iff_nprf_of_qfree` is the same statement on `Q`-free sequents. This
  is [`witness_discharge`](Artifacts/witness_discharge/) in its own form, and
  the calculus with the fewest rule families proved here.
- *Three rule families with an inferred witness.* `OCPrf` has the same
  formulas, clauses and reflexivity clause, and the rules Use, Intro and Open.
  Open has one premise fewer than Name and no parameter: from `D_{x,y} B` and
  a derivation of `A` under the clause `[B(r, 0); y.B(r, y)]` it infers `A`,
  where `r` is read off the rows of `B` at a fresh `b` (`b = r` if `B(b, 0)`
  is literally `0 = 0` and `B(b, 1)` is literally `b = r`, and `b` itself
  otherwise). `ocprf_iff_nprf` proves the same equivalence with the kernel
  as for `WDPrf`. Transport is recovered from a packet with the rows `0 = 0`,
  `x = T`, `H(x) = U`, on which Open selects `T`; ordinary elimination of `D`
  is not a derived rule, so kernel derivations are translated under an
  arbitrary substitution. This is
  [`inferred_witness`](Artifacts/inferred_witness/) and
  [`deterministic_opening`](Artifacts/deterministic_opening/) in their own
  form.
- *Three rule families with a deterministic discharge.* `XCPrf` has Use, Intro
  and Discharge: from `D_{x,y} B` and one derivation of `F` under the clause
  `[B(b, 0); y.B(b, y)]` it infers `F[r/b]`, with the same `r` read off the
  rows of `B`. The clause is opened at the fresh variable and the selected
  witness is substituted in the exported formula. Here the ordinary
  elimination of `D` is a derived rule, since the substitution does nothing
  to a formula that does not mention `b`; so `xcprf_iff_nprf` is proved by a
  rule-by-rule translation of the six-rule calculus `F6Prf`, and soundness by
  reading Discharge as Name at the selected witness. This is
  [`first_instance`](Artifacts/first_instance/) and
  [`clause_discharge`](Artifacts/clause_discharge/) in their own form.
- *Five rules with substitution for the newest variable.* `VCPrf` is the
  forward clause calculus of
  [`variable_substitution`](Artifacts/variable_substitution/): Refl, Sub, Use,
  Elim and Intro on full normal forms, with clauses `[A; y.B(y)]` in the
  context and no `Q`. Sub infers `v = u[t/x]` from `x = t` and `u = v` for the
  newest variable `x` only. That rule is not stable under weakening by a new
  variable, so derivations of `VCPrf` cannot be weakened or renamed;
  `vcprf_iff_nprf` is proved by translating the six-rule calculus `F6Prf`
  under an arbitrary renaming of the source, with a context invariant that is
  a membership and not a derivability (`Cl.Inv`, `F6Prf.toVC`).
- *Seven uniform rules, with another reading of `Q`.* `RPrf` is the calculus
  of [`uniform_progress`](Artifacts/uniform_progress/): hypothesis, the two
  computations, transport in an equation template, and QE, DE, DI whose mode
  is read off the root of the matrix alone. No rule looks at a witness, so
  substitution in derivations is a direct induction. The price is the meaning
  of `Q`: at a literal equation it is progressivity, `∀y (E(y) → E(S y))`.
  So `RPrf` is not the kernel on the same formulas; it is equivalent to it
  through a translation. `NFm.emb` pads every equation below a binder to a
  compound formula, and `rprf_emb_iff` proves that the kernel derives a
  sequent exactly when `RPrf` derives its translation. Equation induction
  and transport in arbitrary formulas are derived inside `RPrf`
  (`RPrf.eqInd`, `RPrf.leibniz`). The reading is faithful as well:
  `rprf_iff_rd` proves that `RPrf` derives a sequent exactly when the kernel
  derives its progressive reading, and every formula of `RPrf` is
  interderivable in `RPrf` with the translation of its reading
  (`REquivIn.emb_rd`). With `NEquiv.rd_emb` these are the two formula round
  trips, on all formulas and over arbitrary contexts.
- *The target-directed elimination.* `TQPrf` is `RPrf` with another
  elimination of `Q`, the rule of
  [`target_closure`](Artifacts/target_closure/): from `Q_y B` and `B(δ_B(t))`
  infer `B(t)`, where `δ_B(t)` is `r` when `B` is a literal equation and `t`
  is literally `S r`, and `0` otherwise. One target term is supplied and no
  orbit term. `tqprf_iff_rprf : TQPrf Γ A ↔ RPrf Γ A` proves that the two
  calculi derive the same sequents on the same formulas, so
  `tqprf_emb_iff` gives the equivalence with the kernel. `TQPrf` is stable
  under renaming and not under substitution.
- *One introduction rule, stable under substitution.* The single
  introduction above tests the witness for being the literal `0`, and a
  substitution can turn a witness into `0`. If instead the fresh variable is
  used exactly when the matrix is literally of the diagonal shape
  `I(y, y; u.h) = I(y, y; v.k)`, the test looks at the matrix alone, and
  substitution for the free variables neither creates nor destroys the shape.
  That calculus, `GPrf`, has seven rules, is closed under substitution by a
  direct induction (`GPrf.subst`), and derives the same sequents
  (`gprf_iff_nprf`). Progress for an arbitrary equation `s(y) = t(y)` is
  recovered through its diagonal lift `I(y, y; u.s) = I(y, y; u.t)` and the
  unconditional equation `sel(y, s(0), I(y, y; u.s(y))) = s(y)`. This is the
  calculus of [`diagonal_guard`](Artifacts/diagonal_guard/).
- *No template.* Transport can be replaced by a rule that is given no
  template at all: from `s = t` and `u = v` infer `v = R(u)`, where `R`
  replaces every occurrence of `s` in `u` by `t`, root first and in one pass
  (`TPrf`, `tprf_iff_nprf`). The rule cannot choose which occurrences to
  replace; transport in a chosen template `h` is recovered with the marker
  `M = I(0, s; u.K)`, whose step term `K` is a numeral larger than `h`, so
  that `h(M)` contains `M` at the template positions and nowhere else. This
  is the rule of [`template_free`](Artifacts/template_free/).
- *Substitution for a parameter.* Transport can also be replaced by the rule
  Param of [`parameter_substitution`](Artifacts/parameter_substitution/): from
  `s = t` and `u = r` infer `r = ψ(s, t, u)`, where `ψ` is `u[t/s]` if `s` is
  a variable, `t` if `u` is `s`, and `u` otherwise. A proper subterm is
  replaced only when the source is a variable (`PPrf`, `pprf_iff_nprf`).
  Transport in a template `h` is recovered under a fresh alias `b = s`, where
  Param at the variable `b` turns `h(b) = h(b)` into `h(b) = h(s)` and into
  `h(b) = h(t)`; the alias is discharged through
  `D_{x,y} (sel(y, s, x) = s)`, proved by cases with the witness `s` and
  eliminated at `y = 1` (`PPrf.aliasE`). The proof of completeness uses the
  variable case and joining at the root only, never the reversal. A
  substitution can turn a variable source into a compound one, so `PPrf` is
  closed under injective renaming (`PPrf.ren`) and not under substitution by a
  direct induction.
- *Substitution at the discharge of a witness.* Transport and DE can be one
  rule: from `D_{x,y} B`, and from `s = t` and `F(s)` in the context opened at
  a fresh `b`, infer `F(t)`, provided it does not mention `b`. With it in
  place of both, the kernel has seven rules (`SDPrf`, `sdprf_iff_nprf`). The
  closed theorem `D_{x,y} (I(0, 0; u.u) = 0)` is proved by cases from a
  computation; a discharge of it that does not use its opened context is
  transport in an arbitrary formula (`SDPrf.tr`), reflexivity is the
  transport of `I(0, a; u.u) = a` along itself, and a constant template gives
  DE (`SDPrf.dE`). Every rule is stable under substitution. This is the
  discharge rule of
  [`substitutive_discharge`](Artifacts/substitutive_discharge/) on the raw
  kernel.
- *QE at a variable or at 1.* The term argument of QE can be restricted to a
  variable and to the numeral `1`: `VQPrf true` has the two rules `qEVar`
  and `qEOne` in place of QE, and derives the same sequents
  (`vqprf_iff_nprf`). An arbitrary target `t` is named by a fresh alias
  `b = t`, whose discharge uses QE at `1` once; QE is applied at the variable
  `b`, and `B(b)` is moved to `B(t)` by the Leibniz rule for `B`. The Leibniz
  rule for a compound formula needs QE at `S z` for its matrix, so the two are
  proved together by induction on the formula (`VQPrf.qELeib`,
  `VQPrf.leibniz`), the Leibniz rule being stated for derivability of the two
  instances over one context, so that no substitution into a derivation is
  used. This is the counterpart, for the kernel, of the clause use without a
  term argument of
  [`deterministic_specialization`](Artifacts/deterministic_specialization/).
  The numeral cannot be dropped: `VQPrf false`, with QE at variables only,
  does not derive `0 = 1` from `Q_y (sel(y, 0, 1) = 0)`, which the kernel
  derives (`vqprf_var_incomplete`). The countermodel reads every variable as
  `0` and every `Q` and `D` formula as true.
- *The shape of the witness of DI.* `DWPrf z v` is the kernel with the
  witness of DI restricted to the literal `0` (if `z`) and to variables (if
  `v`). Each shape alone is incomplete. With `0` alone the calculus is sound
  for the standard reading in which `D_{x,y} B` is read at `x = 0`, and does
  not derive `D_{x,y} (sel(y, 1, x) = 1)` (`dwprf_zero_incomplete`). With
  variables alone it derives no `D` formula at all in the empty context
  without free variables, by a syntactic invariant: there every derivable
  formula is an equation or a closure over an equation
  (`DWPrf.simple`, `dwprf_var_incomplete`). The introduction at a variable
  is enough once every term has a name. `DNPrf` is the kernel with DI at a
  variable only and the axiom scheme `D_{x,y} (sel(y, a, x) = a)` for every
  term `a`, and `dnprf_iff_nprf : DNPrf Γ A ↔ NPrf Γ A`
  (`NativeNamedWitness`). The scheme is the naming matrix of
  [`deterministic_introduction`](Artifacts/deterministic_introduction/):
  opened at a fresh `b` and used at `y = 1` it gives `b = a`, so DI at a term
  `t` is DI at a name of `t` followed by the Leibniz rule. That calculus is
  closed under renaming and not under substitution; its Leibniz rule is
  proved over one context, and a dummy witness in a scope without variables
  is a name of `0`. The two shapes together are enough without the scheme:
  `dwprf_iff_nprf : DWPrf true true Γ A ↔ NPrf Γ A` (`NativeWitnessComplete`).
  The names are derived. With `P` the predecessor term, the name of `P(y)`
  holds at `0` with the witness `0`, and at `S z` with the witness `z`, since
  `z = P(S z)`; so it holds for all `y` by cases with a dummy witness, in
  particular at `S a`, and opening that name gives a variable equal to
  `P(S a) = a`. The two equations of `P` come from a calculus with no
  witness at all, below.
- *The predecessor needs equations only.* `EqPrf` derives an equation from
  equations by five rules: hypothesis, the two computations, transport in one
  term template, and induction for a literal equation with parameters. It
  has no formula other than equations, no coverage `x = 0 ∨ ∃y x = S y`, no
  separation and no case rule. `EqPrf.pred_succ : EqPrf Γ (pred (S t)) t`,
  `EqPrf.pred_zero` and `EqPrf.succ_inj` (`EqKernel`, `EqArith`, `EqParity`,
  `EqCompare`, `EqPred`). The lemmas are those of the `T_eq` development on
  the quotient `EQ Γ` of terms by `EqPrf Γ`; its three Boolean case splits
  and two splits on a selector count become equation cases on a fresh
  variable, that is, the induction rule with an unused hypothesis
  (`EQ.zf_add_zf`, `EQ.mod3_step`, `EQ.sel_cyc_zf`, `EQ.sel_add`,
  `EQ.sel_self_zero`). `EqPrf` embeds in the kernel under any restriction of
  the witness (`EqPrf.toDW`): its induction is QI by progress followed by
  QE. This is the audit of the predecessor in
  [`uniform_raw`](Artifacts/uniform_raw/),
  [`newest_parameter`](Artifacts/newest_parameter/),
  [`parameter_witness`](Artifacts/parameter_witness/) and
  [`no_witness`](Artifacts/no_witness/).
- *A one-iterator selector.* The mode of the single introduction can be read
  off a smaller shape than the diagonal one: progress exactly when the matrix
  is literally `a(x, y) = I(y, a(x, y); u.h)`. That calculus is `MiPrf`
  (seven rules, `miprf_iff_nprf`), and with reflexivity and Eval it is the
  six-rule `M6Prf` (`m6prf_iff_nprf`) of
  [`mirror_core`](Artifacts/mirror_core/). The shape is preserved by
  substitution but can be created by it, so `MiPrf` is closed under injective
  renaming (`MiPrf.ren`), which suffices for weakening under a binder and for
  cut, and not under substitution by a direct induction.
- *Six rules.* Reflexivity and one rule Eval can replace both computation
  equations and transport. Eval infers `r = Φ(s, t, b)` from `s = t` and
  `b = r`, where `Φ` is `t` if `b` is `I(0, s; u.h)`, and `h[t/u]` if `b` is
  `I(S c, a; u.h)` and `s` is `I(c, a; u.h)`. A third case, `Φ = t` if `b` is
  `s`, is derivable from the first through the frame `I(0, s; u.u)`
  ([`equality_from_iteration`](Artifacts/equality_from_iteration/)). With QE, DE
  and the single introduction this is a calculus of six rules, `EPrf`, on the
  unchanged terms and formulas with ordinary substitution, and it derives the
  same sequents (`eprf_iff_nprf`). The computation equations are Eval on two
  reflexivities; transport in a template `h` is one iteration of `h`. This is
  the calculus of
  [`computational_equality`](Artifacts/computational_equality/).
- *Six rules on zero-normal terms.* With the zero computation in the syntax,
  one introduction suffices there too: it is progressive exactly when the
  normalized zero instance of the matrix is literally `r = r`. Hypothesis,
  successor computation, transport in one term, QE, DE and this introduction
  are six rules, `NRPrf` (`nrprf_iff_nprf`, `NRPrf.normal`). This is the
  calculus of [`reflexive_base`](Artifacts/reflexive_base/). Its completeness
  is by translation of the diagonal calculus, with the invariant that a
  literally reflexive hypothesis may be dropped.
- *One successor step.* On zero-normal terms the zero case of Eval is absorbed
  by the syntax, and reflexivity with the single rule Step, from
  `I(c, a; u.h) = t` and `I(S c, a; u.h) = r` infer `r = h[t/u]`, replaces
  both successor computation and transport (`NSPrf`, `nsprf_iff_nprf`,
  `NSPrf.normal`). Equality comes from a pivot of two Steps through
  `I(S 0, x; v.v)`. This is the interface of
  [`uniform_step`](Artifacts/uniform_step/).
- *Seed evaluation.* On zero-normal terms the rule Step can in turn be replaced
  by SeedEval, from `a = b` and `I(S c, a; u.h) = r` infer
  `r = h[I(c, b; u.h)/u]`, whose equation premise is about the seed alone
  (`NVPrf`, `nvprf_iff_nprf`). At the counter `0` the two rules are the same
  inference, which is where the equality reasoning takes place. This is the
  rule of [`seed_evaluation`](Artifacts/seed_evaluation/).
- *One evaluation rule and one introduction on zero-normal terms.* The
  companion calculus of
  [`equality_from_iteration`](Artifacts/equality_from_iteration/) has six
  rules: hypothesis, reflexivity, QE, DE, the single introduction with the
  literal test, and UE, from `I(c, a; u.h) = t` and `I(S c, a; u.h) = r` infer
  `r = h[t/u]` (`ZEPrf`, `zeprf_iff_nprf`). The introduction by cases of an
  equation at the witness `0`, which the single introduction does not have,
  is derived with the zero-normal alias `I(S 0, 0; u.0)` of `0`, with no
  weakening and no cut.
- *A public language for two restrictions at once.* The calculus `PGPrf`
  has the root-determined introduction (progress at a literal equation, cases
  at a compound matrix, no test of the witness) and transport at iterator
  sources only. Every rule of it is a derived rule of the kernel, but a
  hypothesis `x = y` between variables is not a transport source and the
  introduction by cases of an equation is missing. The gated translation
  `pub` replaces every equation `s = t` by `Q_w (I(w, 0; u.s) = I(w, 0; u.t))`.
  Its image is public: every atomic matrix has the guarded shape
  `I(y, 0; u.h)` on both sides (`NFm.pub_guarded`). On it the two calculi
  agree: `pgprf_pub_iff : PGPrf (Γ.map pub) (pub A) ↔ NPrf Γ A`. A gate is
  opened at `S 0` to the wrapped equation `wr s = wr t`,
  `wr s = I(S 0, 0; u.s)`, whose two sides are admissible sources, and is
  closed again by progress. This is the common content of the public
  languages of [`guarded_core`](Artifacts/guarded_core/),
  [`guarded_source`](Artifacts/guarded_source/),
  [`guarded_orbit`](Artifacts/guarded_orbit/),
  [`deterministic_auxiliary`](Artifacts/deterministic_auxiliary/) and
  [`protected_core`](Artifacts/protected_core/). The theorem is proved for
  any gating of equations (`Gating`), and the one-sided guard
  `s = I(w, s; u.t)` of [`mirror_guard`](Artifacts/mirror_guard/) is a second
  instance (`Gating.mirror`, `NFm.pub_mirrored`). `Q` can be removed from
  the public language as well: `NFm.pubD` uses the paired binder with an
  unused witness for every closure, its image has no `Q` and only guarded
  atomic matrices (`NFm.pubD_noQ`, `NFm.pubD_guarded`), and
  `pgprf_pubD_iff : PGPrf (Γ.map pubD) (pubD A) ↔ NPrf Γ A`. That is the
  grammar of the packages: paired binders over guarded equations, with `Q`
  only in the contexts of derivations. The translation cannot be
  dropped: `PGPrf` does not derive `x = z` from `x = y` and `y = z` between
  variables (`pgprf_not_trans`), so on arbitrary sequents it is strictly
  weaker than the kernel (`pgprf_strictly_weaker`). The proof is a reading in
  which a value is a number with a colour, bound variables range over
  ordinary numbers, and an equation holds by number or by adjacent colours;
  every rule of `PGPrf` is sound for it and equality is not transitive.
  The root-determined introduction alone, with unrestricted transport
  (`RDPrf`), is complete on a public language too (`rdprf_pub_iff`) and is
  also strictly weaker on arbitrary formulas: it does not derive
  `D_{x,y} (y = 1)`, which the kernel derives by cases (`rdprf_not_cases`,
  `rdprf_strictly_weaker`). Here the sound reading is the progressive one:
  a closure over a literal equation is read as progressivity. The source
  restriction alone, with the two introductions of the kernel (`TIPrf`),
  contains `PGPrf` (`PGPrf.toTI`), is complete on both public languages
  (`tiprf_pub_iff`, `tiprf_pubD_iff`), and still does not derive
  transitivity between variables (`tiprf_not_trans`): the reading with
  colours is sound for the introduction by cases and for `Q` by progress as
  well. So each restriction is responsible for one loss by itself: iterator
  sources lose transitivity of raw equations, and the root-determined
  introduction loses the introduction by cases of raw equations.
- *Five rules on zero-normal terms, and four schemes.* The clause calculus
  can be put on zero-normal terms with the one successor step as its only
  computation: Refl, Eval, Use, Elim and Intro, each normalizing its
  conclusion, Intro reading its mode off the matrix and the witness (`ZCPrf`,
  `zcprf_iff_nprf`). This is the calculus `C5` of
  [`clausal_single_evaluation`](Artifacts/clausal_single_evaluation/). With
  uniform clauses and the fixed reflexivity clause it has the four schemes
  Use, Step, Open and Close of
  [`clause_contexts`](Artifacts/clause_contexts/) (`ZVPrf`, `zvprf_iff_zcprf`,
  `zvprf_iff_nprf`). Completeness normalizes a derivation of the raw clause
  calculus rule by rule. One case changes under normalization: an
  introduction by cases for an equation whose witness is not the literal `0`
  but has the normal form `0`, which on normal terms would select progress.
  It is made at the witness `w = I(S 0, 0; u.0)` instead, which is
  zero-normal, equal to `0` by one Eval, and not the literal `0`; the
  translation carries the invariant that an assumption `E(t)` of the source
  may be the assumption `E(w)` of the target (`Conv`), and converts at each
  use (`ZCPrf.convEq`). No cut and no renaming of `ZCPrf` derivations is
  needed.
- *Other forms of the source restriction.* For transport in an equation
  template with an uncrossed conclusion, the same restriction needs an
  equation induction and a singleton test, though no logical rule
  (`zprf_iff_nprf`; [`guarded_source`](Artifacts/guarded_source/); class
  `ZKernel`). If transport in arbitrary templates and QE both reverse the
  root equation of their conclusion, it again needs no induction
  (`rprf_iff_nprf`, the module proposed by
  [`reversal_core`](Artifacts/reversal_core/)).

**Which rules cannot be dropped.** Seven of the eight rules of the kernel are
independent of the others (`NativeModels`). A *reading* of the language over
the natural numbers fixes the value of the iterator and the meanings of an
equation, of `Q` and of `D`; one soundness theorem (`FPrf.sound`) asks of a
reading one condition for each rule in use, and each of the following readings
meets the conditions of the other rules and refutes a sequent that the kernel
derives:

| Rule dropped | Reading | Sequent lost |
| --- | --- | --- |
| `I(0, a; u.h) = a` | `I(c, a; u.h)` is `h` applied `c + 1` times to `a` | `I(0, 0; u.S u) = 0` |
| `I(S c, a; u.h) = h[I(c, a; u.h)/u]` | `I(c, a; u.h)` is `a` | `I(1, 0; u.S u) = S I(0, 0; u.S u)` |
| Tr | `s = t` means `s ≤ t` | `0 = 1 ⊢ 1 = 0` |
| QE | every `Q` and `D` formula is true | `Q_y (sel(y, 0, 1) = 0) ⊢ 0 = 1` |
| DE | every `D` formula is true | `D_{x,y} (sel(y, 0, 1) = 0) ⊢ 0 = 1` |
| DI | every `D` formula is false | `D_{x,y} (0 = 0)` |
| Hyp | none: without Hyp a derivation does not depend on its context | `0 = 1 ⊢ 0 = 1` |

The progress rule QI is the eighth. Its independence cannot be shown by a
reading of this kind: over the natural numbers the conditions for DI and DE
already imply the condition for QI, whatever an equation means
(`Sem.Sound.qIInd_of`). It needs a structure with nonstandard numbers in which
both computation equations hold at every count, and is left open here.

The standard reading meets every condition, so the kernel does not derive
`0 = 1` (`native_consistent`). Through the bi-interpretation this is the
consistency of `T_eq` and of iPRA (`teq_consistent`, `pra_consistent`), by a
proof that evaluates iterator terms only.

**Ordinary realization.** `T_eq` is intuitionistic first-order logic with
equality over the same terms, with the two computation equations, coverage
`∀x (x = 0 ∨ ∃y x = S y)`, separation `0 = S 0 → ⊥`, and induction for literal
equations with side assumptions. The reports derive a predecessor, reflection
of equality into a term, quantifier-free induction, pairing and a compiler for
all primitive recursive definitions, in that order, which gives the
bi-interpretation with iPRA.

The complete statement and the written proofs (`inherited_choice_basis.tex`,
`inherited_ordinary_bridge.tex`, `scalar_predecessor.tex`,
`equality_reflection.tex`, `primitive_recursion.tex` from the `certified_zero`
delivery) have been merged into [`docs/Article/`](docs/Article/README.md).

