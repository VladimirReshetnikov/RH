# ConciseIPRA Lean results, proposal status, and further questions

Back to [Lean/ConciseIPRA README](README.md) and [ConciseIPRA README](../../README.md).

### Results

| Statement | Lean | Content |
| --- | --- | --- |
| `T_eq` ≡ iPRA | `biInterp : BiInterp TeqAx PRAAx` | term translations in both directions whose composites are provably the identity: a synonymy |
| | `teq_iff_pra`, `pra_iff_teq` | each theory proves a sequent iff the other proves its translation |
| | `teq_roundTrip`, `pra_roundTrip` | every formula is provably equivalent to its round trip |
| | `teq_consistent_iff` | equiconsistency |
| consistency | `native_consistent`, `teq_consistent`, `pra_consistent` | none of the three systems derives `0 = 1`: the kernel is sound for the standard reading over the natural numbers (`NPrf.sound_std`), and the bi-interpretation carries this to `T_eq` and iPRA |
| independence of the rules | `indep_hyp`, `indep_iterZero`, `indep_iterSucc`, `indep_trOne`, `indep_qE`, `indep_dE`, `indep_dICase` | for each of seven rules, a sequent that the kernel derives and the kernel without that rule (`FPrf`) does not; six by a reading over the natural numbers (`FPrf.sound`, `Sem.Sound`), Hyp by `FPrf.ctx` |
| | `Sem.Sound.qIInd_of` | over the natural numbers the conditions for DI and DE imply the condition for QI by progress, so its independence is not reachable by such a reading |
| kernel = reports' calculus | `iprf_iff_nprf : IPrf Γ A ↔ NPrf Γ A` | Tr in one term and QI by progress derive the same sequents as Tr in arbitrary templates and witnessed DI by progress |
| | `NPrf.trEq`, `NPrf.tr`, `NPrf.dIProg` | transport in an equation template (two steps) and the two inherited rules, as derived rules of the kernel |
| no literal-zero source | `oprf_iff_nprf : OPrf Γ A ↔ NPrf Γ A` | the kernel's transport restricted to sources other than the literal `0` derives the same sequents, with no induction |
| | `zprf_iff_nprf : ZPrf Γ A ↔ NPrf Γ A` | the same for uncrossed transport in an equation template, by an equation induction and a singleton test |
| no template | `tprf_iff_nprf : TPrf Γ A ↔ NPrf Γ A`, `Tm.rep_marker`, `NPrf.repEq` | transport replaced by replacement of all occurrences of the source; a chosen template is recovered with an oversized marker |
| substitution for a parameter | `pprf_iff_nprf : PPrf Γ A ↔ NPrf Γ A`, `PPrf.aliasE`, `PPrf.trOne`, `Tm.psi_rn` | transport replaced by Param: a proper subterm is replaced only when the source is a variable; a template is recovered under a fresh alias, discharged through a `D` formula |
| substitutive discharge | `sdprf_iff_nprf : SDPrf Γ A ↔ NPrf Γ A`, `SDPrf.tr`, `SDPrf.dE`, `SDPrf.subst` | one rule in place of transport and DE; seven rules, each stable under substitution |
| QE at a variable or at `1` | `vqprf_iff_nprf : VQPrf true Γ A ↔ NPrf Γ A`, `VQPrf.qE`, `VQPrf.leibniz`, `VQPrf.aliasE` | the term argument of QE restricted to a variable or the numeral `1`; an arbitrary target is named by a fresh alias and reached by the Leibniz rule |
| the witness of DI needs both shapes | `DWPrf`, `Tm.IsWit`, `DWPrf.sound`, `dwprf_zero_incomplete`, `NFm.Simple`, `DWPrf.simple`, `dwprf_var_incomplete` | DI at the literal `0` alone does not derive `D_{x,y} (sel(y, 1, x) = 1)`, by the reading of `D` at `x = 0`; DI at variables alone derives no `D` formula in the empty context without free variables |
| the literal `0` and variables suffice as witnesses of DI | `dwprf_iff_nprf : DWPrf true true Γ A ↔ NPrf Γ A`, `DWPrf.names`, `DWPrf.namePQ`, `DWPrf.nameOf`, `DWPrf.qI`, `DWPrf.ofEq`, `EqPrf.toDW`, `NFm.nameP` | DI by cases at `0` or at a variable, and at no other term, derives what the kernel derives; every term has a name there, through the predecessor |
| the predecessor in the equational calculus | `EqPrf`, `EqPrf.pred_succ : EqPrf Γ (Tm.pred (succ t)) t`, `EqPrf.pred_zero`, `EqPrf.succ_inj`, `EqPrf.substW`, `EQ`, `EQ.eqInd`, `EQ.pred_succ`, `EQ.zf_add_zf`, `EQ.mod3_step`, `EQ.sel_cyc_zf`, `EQ.sel_add` | five rules on equations only (hypothesis, two computations, one-template transport, equation induction) derive `P(0) = 0` and `P(S t) = t`; no coverage, separation or case rule; no `Classical.choice` |
| DI at a variable, with a name for every term | `DNPrf`, `dnprf_iff_nprf : DNPrf Γ A ↔ NPrf Γ A`, `dwprf_complete_iff_names`, `DNPrf.toDW`, `DNPrf.name`, `DNPrf.dIVar`, `DNPrf.aliasE`, `DNPrf.qI`, `DNPrf.leibniz`, `DNPrf.dIEq`, `DNPrf.dICase`, `DNPrf.ren`, `NFm.aliasM_subst` | the introduction takes no term: its witness is a variable, and the axiom scheme `D_{x,y} (sel(y, a, x) = a)` names every term; equivalent to the kernel on all sequents |
| QE at variables only is weaker | `vqprf_var_incomplete`, `VQPrf.zsound`, `NFm.zt` | `Q_y (sel(y, 0, 1) = 0) ⊢ 0 = 1` is derivable in the kernel and not with QE at variables only; the countermodel reads variables as `0` and `Q`, `D` formulas as true |
| uncrossed one-term transport | `uprf_iff_nprf : UPrf Γ A ↔ NPrf Γ A` | from `s = t` and `h(s) = r` infer `h(t) = r`: the crossing is not essential when sources are unrestricted |
| one introduction rule | `wprf_iff_nprf : WPrf Γ A ↔ NPrf Γ A` | the seven-rule calculus with the single, syntax-directed introduction derives the same sequents |
| seven rules | `mprf_iff_nprf`, `mprf_iff_iprf : MPrf Γ A ↔ IPrf Γ A` | one-term transport at sources other than the literal `0` and the single introduction together derive the sequents of the reports' calculus |
| substitution-stable introduction | `gprf_iff_nprf : GPrf Γ A ↔ NPrf Γ A`, `GPrf.subst` | one introduction whose mode is read off the diagonal shape of the matrix; closed under substitution by direct induction |
| one-iterator selector | `miprf_iff_nprf : MiPrf Γ A ↔ NPrf Γ A`, `m6prf_iff_nprf : M6Prf Γ A ↔ NPrf Γ A`, `MiPrf.ren` | the single introduction with the mirror test `a = I(y, a; u.h)`; seven rules, and six with reflexivity and Eval; closed under injective renaming |
| six rules, substitution-stable | `sprf_iff_nprf : SPrf Γ A ↔ NPrf Γ A`, `SPrf.subst` | Hyp, Refl, Eval, QE, DE and the diagonal DI: closed under substitution by direct induction; the equivalence uses `propext` and `Quot.sound` only |
| three families, evaluation at the discharge | `e3prf_iff_vprf : E3Prf Γ A ↔ VPrf Γ A`, `e3prf_iff_nprf_of_qfree`, `E3Prf.toVPrf`, `VPrf.toE3`, `E3Prf.theta`, `Rho`, `Rho.functional`, `Rho.total`, `UCl.rn` | Use, Intro and one rule that opens `D B`, evaluates one step `ρ_E(F)` and discharges the witness, in place of Eval and Elim; equivalent to uniform clause use on every clause context, without `Classical.choice` |
| one-body contexts | `obprf_iff_nprf : OBPrf (Γ.map NFm.gb) A ↔ NPrf Γ A` for `Q`-free `Γ`, `A`; `obprf_unQ_iff_nprf`, `obprf_iff_cprf`, `OBPrf.toNPrf`, `CPrf.toOB`, `OBPrf.conv`, `OBPrf.access`, `OBPrf.gtZero`, `LEq`, `Org`, `NFm.gt`, `NFm.gb` | Refl, Eval, Use, Open and Intro with a context of single bodies `B(y)` read as `B(0) → ∀y B(y)`; an assumption is a gate body; no antecedent field and no hypothesis rule |
| five rules, clauses | `cprf_iff_nprf : CPrf (asm ∘ unQ) Γ (unQ A) ↔ NPrf Γ A`, `cprf_iff_nprf_of_qfree`, `CPrf.qfree` | Refl, Eval, Use, Elim and Intro on Eq/D formulas with clause contexts; no `Q`, no computation axiom, no transport rule |
| five rules, clauses, substitution-stable | `kprf_iff_nprf_of_qfree`, `kprf_iff_nprf`, `KPrf.subst`, `KPrf.qfree` | the clause calculus with the diagonal introduction; closed under substitution by direct induction |
| four families, one axiom clause | `vprf_iff_cprf`, `vprf_iff_nprf_of_qfree` | Use, Eval, Elim, Intro with clauses of at most one antecedent and the fixed clause `[; y. y = y]`; no reflexivity rule |
| six rules | `eprf_iff_nprf : EPrf Γ A ↔ NPrf Γ A`, `eprf_iff_iprf` | Hyp, Refl, Eval, QE, DE and the single DI: one rule for equality and computation, no computation axiom and no template |
| one computation rule | `nzprf_iff_nprf : NZPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`, `nzprf_iff_pra` | the kernel without the zero computation rule, on zero-normal terms with normalizing substitution, derives the normal form of every kernel sequent and nothing else |
| six rules, zero-normal | `nrprf_iff_nprf : NRPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`, `NRPrf.normal` | no zero computation rule and one introduction, progressive exactly at a literally reflexive normalized base |
| full normal forms | `Tm.full`, `Tm.nbe`, `Tm.nbe_sub`, `Tm.nbe_nbe`, `Tm.full_subst_congr`, `NPrf.eqFull`, `equivFull` | the normalizer for both computations, by evaluation; its coherence with substitution and renaming; correctness in the kernel |
| no computation rule | `fnprf_iff_nprf : FNPrf (Γ.map NFm.full) A.full ↔ NPrf Γ A`, `fnprf_iff_nprf_of_normal`, `fnprf_iff_pra` | Hyp, Refl, Tr, QE, DE, DI by cases and QI by progress on full normal forms; both computation equations hold by syntax |
| opening with an inferred witness | `foprf_iff_nprf : FOPrf (Γ.map NFm.full) A.full ↔ NPrf Γ A`, `NFm.owit`, `NPrf.owitQ`, `NPrf.toFO` | DE replaced by the opening at the witness read off two rows of the normalized matrix |
| substitution for a variable only | `vsprf_iff_nprf : VSPrf (Γ.map NFm.full) A.full ↔ NPrf Γ A`, `VSPrf.packet`, `NPrf.toVS` | on full normal forms, `x = t`, `u = v` ⊢ `v = u[t/x]` is the only equality rule; transport by a naming packet |
| equality at the discharge of a witness | `nmprf_iff_nprf : NMPrf (Γ.map NFm.full) A.full ↔ NPrf Γ A`, `NMPrf.packet`, `NMPrf.dE` | six rules on full normal forms: Name in place of transport and DE |
| six rules on full normal forms | `f6prf_iff_nprf : F6Prf (Γ.map NFm.full) A.full ↔ NPrf Γ A`, `F6Prf.dIZero`, `FNPrf.toF6` | Hyp, Refl, Tr, QE, DE and one introduction selected by the matrix and the witness; no computation rule |
| five rules on full normal forms | `n5prf_iff_nprf : N5Prf (Γ.map NFm.full) A.full ↔ NPrf Γ A`, `n5prf_iff_pra`, `NMPrf.toN5` | Hyp, Refl, Name, QE and one introduction; formula contexts |
| three rule families on full normal forms | `wdprf_iff_nprf : WDPrf (UCl.refl :: Γ.map fun X => UCl.asm (NFm.unQ X).full) (NFm.unQ A).full ↔ NPrf Γ A`, `wdprf_iff_nprf_of_qfree`, `wdprf_iff_pra`, `WDPrf.qfree`, `N5Prf.toWD` | Use, Intro and Name with clause contexts and the reflexivity clause; no `Q` |
| three rule families with an inferred witness | `ocprf_iff_nprf : OCPrf (UCl.refl :: Γ.map fun X => UCl.asm (NFm.unQ X).full) (NFm.unQ A).full ↔ NPrf Γ A`, `ocprf_iff_nprf_of_qfree`, `ocprf_iff_pra`, `OCPrf.qfree`, `OCPrf.packet`, `NFm.owit_rn`, `NFm.not_otest_tz`, `NPrf.toOC` | Use, Intro and Open at the witness read off two rows; no transport, no supplied term, no `Q` |
| three rule families with a deterministic discharge | `xcprf_iff_nprf : XCPrf (UCl.refl :: Γ.map fun X => UCl.asm (NFm.unQ X).full) (NFm.unQ A).full ↔ NPrf Γ A`, `xcprf_iff_nprf_of_qfree`, `xcprf_iff_pra`, `XCPrf.qfree`, `XCPrf.dE`, `XCPrf.packet`, `XCPrf.toWD`, `F6Prf.toXC` | Use, Intro and Discharge: the clause is opened at the fresh variable and the selected witness is substituted in the exported formula |
| substitution for the newest variable | `v0prf_iff_nprf : V0Prf (Γ.map NFm.full) A.full ↔ NPrf Γ A` | the rule of `VSPrf` restricted to the variable of index `0` |
| seven uniform rules, `Q` at an equation read as progressivity | `rprf_emb_iff : RPrf (Γ.map NFm.emb) A.emb ↔ NPrf Γ A`, `rprf_iff_rd : RPrf Γ A ↔ NPrf (Γ.map NFm.rd) A.rd`, `REquivIn.emb_rd`, `rprf_iff_pra`, `rprf_emb_iff_pra`, `RPrf.toNPrf`, `rprf_consistent`, `NPrf.toR`, `NEquiv.rd_emb`, `RPrf.eqInd`, `RPrf.leibniz`, `RPrf.subst` | QE, DE and DI read their mode off the matrix root; equivalence with the kernel through the padding translation |
| no odd cycle of the successor without progress | `NoInd.no_odd_cycle : K Γ (S^(2i+1) c = c) → K Γ (0 = 1)`, `NoInd.no_succ_fixed`, `NoInd.succ_ne_self`, `NoInd.zf3`, `Rules.noInd`, `NoInd.cases` | the kernel without `Q` by progress refutes `S c = c` and every successor cycle of odd length; a constraint on any countermodel for the independence of that rule |
| the seed cannot be fixed to zero | `ZTm.mono`, `ZTm.no_zero_test`, `Tm.val_zf` | zero-seeded recursor terms denote monotone functions; the kernel's terms define the zero test |
| replacement of one occurrence | `lprf_iff_nprf : LPrf Γ A ↔ NPrf Γ A`, `lprf_iff_uprf`, `Reach.subst`, `LPrf.ofReach`, `Tm.Hole`, `Tm.Free` | transport replaced by replacement at one hole of a term context, below binders as well |
| the reflexive-base introduction on raw terms | `rrprf_iff_nprf : RRPrf Γ A ↔ NPrf Γ A`, `rrprf_iff_pra`, `NFm.isRefl_rn`, `RRPrf.ren`, `RRPrf.decS`, `RRPrf.decT`, `RRPrf.qInd` | seven rules without normalization; progress exactly when `B(t, 0)` is literally `r = r` |
| the public language is necessary | `pgprf_not_trans`, `pgprf_strictly_weaker : ∃ Γ A, NPrf Γ A ∧ ¬ PGPrf Γ A`, `PGPrf.sound`, `Colour.T_recolor`, `Colour.T_Q_eq`, `Colour.tr_sound` | transitivity between variables is not derivable with the root-determined introduction and transport at iterator sources; a sound reading with a non-transitive equality |
| transport at iterator sources alone | `TIPrf`, `PGPrf.toTI`, `TIPrf.ofDIEta`, `tiprf_pub_iff (g : Gating) : TIPrf (Γ.map (NFm.pub g)) (A.pub g) ↔ NPrf Γ A`, `tiprf_pubD_iff`, `TIPrf.sound`, `tiprf_not_trans`, `tiprf_strictly_weaker : ∃ Γ A, NPrf Γ A ∧ ¬ TIPrf Γ A` | the kernel with its two introductions and transport at iterator sources only: complete on a public language, and transitivity between variables is not derivable, so the source restriction alone causes that loss |
| the root-determined introduction alone | `rdprf_pub_iff (g : Gating) : RDPrf (Γ.map (NFm.pub g)) (A.pub g) ↔ NPrf Γ A`, `rdprf_not_cases`, `rdprf_strictly_weaker : ∃ A, NPrf [] A ∧ ¬ RDPrf [] A`, `RDPrf.sound`, `Prog.T`, `nprf_cases_example`, `pgprf_not_cases` | complete on a public language with unrestricted transport; on arbitrary formulas the introduction by cases of an equation is not derivable, by the progressive reading over the natural numbers |
| a public language without `Q` | `pgprf_pubD_iff : PGPrf (Γ.map NFm.pubD) A.pubD ↔ NPrf Γ A`, `pgprf_pubD_iff_pra`, `NFm.pubD_noQ`, `NFm.pubD_guarded`, `NEquiv.pubD`, `PGPrf.atomE`, `PGPrf.atomI`, `PGPrf.dumE`, `PGPrf.dumI` | formulas built from the paired binder and guarded equations only; no `Classical.choice` |
| the guarded public languages | `pgprf_pub_iff (g : Gating) : PGPrf (Γ.map (NFm.pub g)) (A.pub g) ↔ NPrf Γ A`, `pgprf_pub_iff_pra`, `Gating.gate`, `Gating.mirror`, `NFm.pub_guarded`, `NFm.pub_mirrored`, `NEquiv.pub`, `PGPrf.trW`, `PGPrf.subst` | the root-determined introduction and transport at iterator sources only, on formulas whose atomic matrices are guarded (two-sided, or the one-sided mirror guard); no `Classical.choice` |
| the mixed closure | `mcprf_iff_rprf : MCPrf Γ A ↔ RPrf Γ A`, `mcprf_iff_rd`, `mcprf_emb_iff`, `mcprf_consistent` | the uniform rules with transport in formula templates as primitive |
| the target-directed elimination of `Q` | `tqprf_iff_rprf : TQPrf Γ A ↔ RPrf Γ A`, `tqprf_iff_rd : TQPrf Γ A ↔ NPrf (Γ.map NFm.rd) A.rd`, `tqprf_emb_iff : TQPrf (Γ.map NFm.emb) A.emb ↔ NPrf Γ A`, `tqprf_consistent`, `TQPrf.eqInd`, `TQPrf.orbit`, `TQPrf.ren` | QE with one target: a successor target asks for the predecessor instance, any other target for the instance at zero |
| five rules with clauses and substitution for the newest variable | `vcprf_iff_nprf : VCPrf (Γ.map fun X => Cl.asm (NFm.unQ X).full) (NFm.unQ A).full ↔ NPrf Γ A`, `vcprf_iff_nprf_of_qfree`, `vcprf_iff_pra`, `VCPrf.qfree`, `VCPrf.packet`, `Cl.rep`, `Cl.Inv`, `F6Prf.toVC` | Refl, Sub, Use, Elim and Intro with clause contexts; no `Q`, no transport in a template |
| five rules on zero-normal terms | `zcprf_iff_nprf : ZCPrf (Γ.map fun X => Cl.asm (fnf (unQ X))) (fnf (unQ A)) ↔ NPrf Γ A`, `zcprf_iff_nprf_of_qfree`, `CPrf.toZC`, `Conv` | Refl, one Eval scheme, Use, Elim and Intro on zero-normal terms with clause contexts |
| four schemes on zero-normal terms | `zvprf_iff_zcprf`, `zvprf_iff_nprf` | Use, Step, Open, Close with uniform clauses and the fixed reflexivity clause |
| seed evaluation | `nvprf_iff_nprf : NVPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`, `NVPrf.normal` | on zero-normal terms, reflexivity and SeedEval in place of successor computation and transport |
| one evaluation rule, six rules | `zeprf_iff_nprf : ZEPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`, `zeprf_iff_pra`, `ZEPrf.normal`, `ZN.dICase`, `ZN.qInd` | on zero-normal terms, reflexivity, the rule UE and the single introduction with the literal test |
| equality in the initializer | `niprf_iff_nprf : NIPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`, `niprf_iff_pra`, `NIPrf.normal`, `NIPrf.root`, `NIPrf.trOneNf` | on zero-normal terms, replacement of an iterator's initializer as the only equality rule; no reflexivity rule and no template |
| one successor step | `nsprf_iff_nprf : NSPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`, `NSPrf.normal` | on zero-normal terms, reflexivity and Step in place of successor computation and transport |
| | `NZPrf.normal`, `nzprf_iff_nprf_of_normal` | it derives only zero-normal formulas from zero-normal hypotheses, and on those sequents it agrees with the kernel |
| crossed transport | `Reversal.rprf_iff_nprf : Reversal.RPrf Γ A ↔ NPrf Γ A`, `reversal_iff_pra` | root-reversing transport and QE with nonzero sources; equality recovered without induction |
| closure criterion | `Teq.closure_iff_progress` | for quantifier-free `φ`, with `B = φ(0)`, `C = B → ∀y φ(y)` and `P = ∀y (φ(y) → φ(S y))`: `T_eq ⊢ (C ↔ P) ↔ (¬B → P)`; and `P → C` always |
| | `Teq.ex_closure_iff_progress` | after binding a parameter `x` existentially, as in the reading of `D`: `T_eq ⊢ (∃x C ↔ ∃x P) ↔ ((∃x ¬B) → ∃x P)` |
| uniqueness of iteration | `NPrf.uniq` | from `f(S z) = h(f(z))` with `z` fresh, `f(t) = I(t, f(0); u.h)`: a derived rule of the kernel, by one equation induction |
| native → `T_eq` | `NPrf.sound` | `NPrf Γ A → Γ.map toFm ⊢[TeqAx] A.toFm` for the ordinary readings of `Q` and `D` |
| `T_eq` → native | `NPrf.ofPrf` | `Γ ⊢[TeqAx] φ → NPrf (Γ.map ofFm) (ofFm φ)`, where `ofFm` replaces each connective by its native macro |
| native = `T_eq` | `NPrf.iff_teq`, `Teq.iff_native` | faithfulness of both readings |
| | `NEquiv.ofFm_toFm`, `Teq.iff_toFm_ofFm` | both round trips are the identity up to interderivability / provable equivalence |
| native ≡ iPRA | `native_iff_pra`, `pra_iff_native` | the native calculus proves a sequent iff iPRA proves its reading, and conversely |
| | `native_roundTrip`, `pra_native_roundTrip` | both composites through iPRA are the identity up to equivalence |
| | `native_inconsistent_iff` | `NPrf [] (0 = 1)` iff iPRA proves `⊥` |

The main chain (every module except the twenty kernel comparisons,
`ZeroNormalization`, `NativeZeroNormal`, `NativeZeroStep`, `NativeZeroSeed`, `NativeZeroEval`, `NativeInitializer`,
`NativeZeroReflexive`, `NativeZeroClausal`, `FullNormalization`, `NativeFullNormal`,
`NativeInferredWitness`, `NativeVariableSubstitution`, `NativeNewestVariable`, `NativeWitnessDischarge`, `NativeFullSix`,
`NativeFullFive`, `NativeNameClauses`, `NativeOpenClauses`, `NativeExportClauses`,
`NativeVariableClauses`, `NativeProgressive`, `NativeProgressiveRules`,
`NativeProgressiveLeibniz`, `NativeProgressiveEmbedding`, `NativeTargetClosure`,
`NativeProgressiveRoundTrip`, `NativeMixedClosure`, `NativePublic`, `NativePublicD`, `NativePublicNecessary`, `NativeRootDetermined`, `NativeIteratorSource`,
`NativeRawReflexive`, `NativeOneOccurrence`, `NativeNoFixedPoint`,
`ZeroSeedObstruction`,
`NativePrefix`, `NativeUniqueness`, `NativeModels`, `NativeWitnessShape`,
`NativeWitnessComplete`, `EqKernel`, `EqArith`, `EqParity`, `EqCompare`, `EqPred` and
`TeqClosure`) is 4,872
lines; it was 5,984 before the shortening passes. The larger cuts: cut for
natural deduction is a six-line induction on the context, by implication
introduction and elimination, instead of an induction over the seventeen
rules; weakening and substitution share one induction; simultaneous
congruence uses one extra variable; the equality bootstrap of the native
calculus is four single rule applications; reflection of quantifier-free
formulas is proved as an equivalence of Lean propositions,
`mk Γ (chi φ) = 0 ↔ Γ ⊢ φ`, from which the formula of `T_eq` follows. A dependency-closure scan of the
end results, computed inside Lean from the proof terms, finds no further
unused theorem apart from `rfl` lemmas that `simp` uses silently and the
derived rule `NPrf.eqInd`, which only the comparison modules use; a duplicate
of `NFm.map_shift_subst_repl` was removed. In the arithmetic of `T_eq`,
`Q.eqInd` finds its base and its step by `simp` when they are not given, the
computation lemmas of the iterator-defined operations are single terms where
the instance of the computation equation is the statement up to unfolding, and
a quotient induction with one closing step is one line. In the round trip
through iPRA, a recursion which ignores its counter is the iterator of any
provably equal body (`Q.prc_itG`), by one equation induction; that the
iterator respects its body is two instances of it, so no separate uniqueness
or body-congruence induction remains. In the native calculus, ex falso is one
transport of the selector `sel(v, 0 = 0, A)` along `0 = 1` (`NPrf.botE`),
in place of an induction on the formula, and the two collapses of a
trivially guarded `Q` (`NEquiv.qSel`, `NEquiv.qGate`) are instances of one
lemma (`NEquiv.qTriv`). The round trip `T_eq → iPRA → T_eq` of a term is
the soundness of the back translation applied to the evaluation equation of
its code (`RoundTrip.sigma_tau`), not a fourth induction on terms; the
native universal quantifier `all X = X(0) ∧ Q X` is read through the
conjunction lemma and one propositional step; and case distinctions use
`Teq.casesOn` in place of coverage followed by an explicit existential
elimination and weakening. On the iPRA side, uniqueness of primitive
recursion at a parameter substitution (`ToPRA.prec_uniq`, one
quantifier-free induction) gives both the extensionality of the simulated
iterator and the round trip of a recursion symbol, and the successor
equation of that round trip is the translated axiom `FromPRA.ax_precSucc`
rather than a second proof of the same recursion equation. The equality test
of `T_eq` is the symmetric `sel(a ∸ b, b ∸ a, 1)`, whose reflection follows
from the additive witness of the order in four lines, and nine composition
lemmas of native substitution are instances of `NFm.subst_comp`. The
predecessor follows the diagonal lemma of `orbit_equality`: `Q.pred_succ` is
one equation induction on `pred (S x) = x` from the conjugacy of the
saturating counters and `bump 1 0 = 0`, so the comparator diagonal
`cmp (S x) x = 0` and the invariant `sat x (S x) = x` below the cap, each an
induction of its own, are gone (likewise in `EqPred`). The order is
obtained from the maximum identity `x + (y ∸ x) = y + (x ∸ y)` (one equation
induction) in place of a selector-guarded witness invariant, and the
logarithm counter of the pairing from the one-parameter invariant
"`2 ^ i ≤ k` implies `lgc i k = i`", so the monotonicity of `2 ^ x` and
transitivity of the order are not needed. In the native round trip, a
disjunction is read back by closure by cases on a formula (`Teq.caseAll`)
instead of coverage, existential elimination and transport of the selector;
`Q` introduction factors through `D` introduction at the witness `0` and the
dummy-witness elimination `NPrf.dDummyE`, as the article states it; the
forward half of the composite reading of `Q` is derived unshifted and then
shifted; and the elimination of a universal statement at its own variable is
one instance of `NPrf.allShiftE`. The translation into iPRA compiles iPRA
terms rather than iterator terms (`ToPRA.pcode`: projections and
compositions), so the evaluation of a code is a two-case fact about iPRA,
`FromPRA.code (pcode p)` is `sigma p` syntactically, and
`RoundTrip.sigma_tau` is one direct induction; the recursion equations of the
code of `prec f g` are proved once (`FromPRA.code_prec_zero/succ`) and the
translated defining axioms follow from them. In the foundations,
composition of renamings is a corollary of the substitution laws
(`Tm.ren_ren` via `ren_eq_sub`), the congruence and one-variable Leibniz
rules hand `Fin.cases` straight to the Leibniz rule of the calculus,
weakening and the extension maps of `Lindenbaum` are single instances of
`substWeaken`, and the quantifier congruences of `Interpretation` weaken by
`wk` without subset lemmas. In the
round trip through `T_eq`, the steps of each chain of equations are composed
directly instead of being stated twice, and the step shared by three of the
chains is one lemma (`RoundTrip.tau_subst_code`).

All modules build without `sorry` or warnings. The final theorems depend
only on Lean's `propext`, `Classical.choice` and `Quot.sound` (the `T_eq` ≡
iPRA part on `propext` and `Quot.sound` alone); there are no added axioms and
no `native_decide`.


### Proposals and their status in Lean

| Package | Status in Lean |
| --- | --- |
| `one_context` | Adopted: its rule is the kernel's transport rule `NPrf.trOne`. The equality bootstrap became four single applications of it, and the two-template rule is the derived `NPrf.trEq`. Its seven-constructor variant is `WPrf`. The delivered modules are superseded by the kernel change. |
| `one_sided_transport` | Proved: its calculus is `MPrf` (`mprf_iff_nprf`, `mprf_iff_iprf`), and its strengthening, that the first computation equation and the restricted rule recover all equality reasoning, is the class `OKernel` (`OKernel.trOneF`, `oprf_iff_nprf`). Written here against the new kernel before the package was read; the delivered module follows the same steps. |
| `export_specialization` | Proved, for its newest-parameter calculus `𝒳_ν` (`NativeNewestUse`): `XNPrf` is `XCPrf` with Use at `Tm.newest` (the variable `0`, or `0` in an empty scope) and reflexivity at every term; `xnprf_iff_xcprf` with the reflexivity clause, and `xnprf_iff_nprf_of_qfree`. A Use at `t` is a discharge of the name formula of the normal form of `t` around a Use at the fresh variable (`XCPrf.toXN`, with a renaming and a context extension). The node count `n + 3u` is not formalized; its checker results concern Python programs. |
| `476_byte_presentation` | Proved, for the three-family calculus `PD` (`NativePartialDischarge`): `RhoPlus` is the partial evaluation step `ρ⁺` (the zero and successor rows of `ρ` and the identity only at an auxiliary formula with root `D`; `RhoPlus.toRho`); `PDPrf` has Use, the diagonal Intro of `KPrf` and the discharge through `ρ⁺`; `KUPrf` is `K^u`, the uniform clause calculus with the diagonal introduction. `pdprf_iff_kuprf` on every clause context, `kuprf_iff_kprf` with the reflexivity clause, hence `pdprf_iff_nprf_of_qfree`. The tree-preserving substitution theorem of the package is not needed for these proofs and is not formalized. Its checker results concern Python programs. |
| `abstraction_and_refinements` | Proved, for the calculus `A₇` (`NativeAbstraction`): `APrf` has hypothesis, the two computations, backward replacement `bRep` (from `s = t` and `Rep_t^s(u) = r` infer `r = u`), elimination by abstraction `aqE` (from `Q_y Rep_t^y(A)` and `Rep_t^0(A)` infer `A`), `dE` and the single introduction of `WPrf`, and `aprf_iff_nprf : APrf Γ A ↔ NPrf Γ A`. Replacement and abstraction are one operation, `Tm.rpl t v σ`, whose tests look only at the source term, so it commutes with substitution (`Tm.rpl_comp`) and with injective renaming of the source (`Tm.rpl_ren`); `APrf` is closed under weakening and injective renaming (`APrf.ren`). Equality, congruence and transport in a term template come from the first computation and `bRep` with the marker; closure by cases from the introduction at the witness `I(0, 0; u.0)`; transport in formula templates and `QE` together by induction on the number of binders (`APrf.trEl`), `QE` being `aqE` at the marker of the matrix (`NFm.abs_mark`, `NFm.rep_mark`) followed by transport along `marker = t`. Its checker results concern Python programs. |
| `kernel_refinement` | Its checker results concern Python programs. Its note on replacement in the left side of an equation is proved with a term template in place of a context with exactly one hole: `uprf_iff_nprf`. The rule of the note itself, with a context that has exactly one hole, is proved as well (`NativeOneOccurrence`): `LPrf` has LOR, from `s = t` and `C[s] = r` infer `C[t] = r` with `Tm.Hole 0 C`, and `lprf_iff_nprf : LPrf Γ A ↔ NPrf Γ A`. The reduction of a template to single occurrences is `Reach.subst`: the instances `h(s)` and `h(t)` are connected by single replacements, by induction on `h`; below a binder the hole and the bound variable are exchanged (`Reach.iterH`). |
| `compact_update` | Its checker results concern Python programs. Its closure criterion is proved in `T_eq` for every quantifier-free formula: `Teq.closure_iff_progress`, with `Teq.closure_of_progress` and the decidability lemma `Teq.qfDec` (`TeqClosure`). The variant after existential binding is `Teq.ex_closure_iff_progress`. |
| `uniform_progress` | One direction is proved (`NativeProgressive`). `RPrf` is its seven-rule calculus (Hyp, the two computations, transport in an equation template, and QE, DE, DI with the mode read off the root of the matrix). `NFm.rd` reads `Q_y E` at a literal equation as `∀y (E(y) → E(S y))`, and `D_{x,y} E` as `∃x ∀y (E(x,y) → E(x,S y))`, in the kernel's language. `RPrf.toNPrf : RPrf Γ A → NPrf (Γ.map NFm.rd) A.rd`, hence `rprf_sound_pra` and `rprf_consistent`. The only rule that needs an argument is QE at an equation (`NPrf.progE`, an equation induction). Inside `RPrf`, substitution in derivations is a direct induction (`RPrf.subst`; no rule looks at a witness), the equality rules and the kernel's transport are derived, and equation induction is recovered (`RPrf.eqInd`): the introduction at an equation with an unused witness coordinate, its elimination, and QE with the source `0`, whose conclusion `E(I(0, u; v.S v))` is `E(u)` by the first computation equation (`NativeProgressiveRules`). Transport in an arbitrary formula, which is not primitive in `RPrf`, is derived by induction on the formula (`RPrf.leibniz`, `RPrf.tr`, `NativeProgressiveLeibniz`): at a compound matrix the redex `I(0, c; v.S v)` left by QE is removed by the induction hypothesis, and at a literal equation one progress step is QE with the initializer `1` and `I(z, 1; v.S v) = S z`. The converse is proved for the translation of the package (`NativeProgressiveEmbedding`): `NFm.emb` pads every equation below a binder to the compound formula `D_{r,v} (sel(v,0,s) = sel(v,0,t))`; an equation and its padding are interderivable in `RPrf` (`RPrf.padI`, `RPrf.padE`); every kernel derivation translates (`NPrf.toR`); in the kernel the progressive reading of the translation of a formula is equivalent to the formula (`NEquiv.rd_emb`). Hence `rprf_emb_iff : RPrf (Γ.map NFm.emb) A.emb ↔ NPrf Γ A` and `rprf_emb_iff_pra`. The other formula round trip is proved too (`NativeProgressiveRoundTrip`): in `RPrf`, over every context, a formula `B` is interderivable with `emb (rd B)` (`REquivIn.emb_rd`), hence `rprf_iff_rd : RPrf Γ A ↔ NPrf (Γ.map NFm.rd) A.rd` and `rprf_iff_pra`. No rule for the connectives of `NativeLogic` is re-proved inside `RPrf`: at a literal equation, one direction is the translation of a short kernel derivation (`RPrf.progBack`); for the other, one step of progress at a term is itself a closure over an equation (`NFm.stepM`), `RPrf` derives the translation of that closure (`RPrf.stepQ`), and the kernel derives progressivity from it (`RPrf.progForth`). So the two calculi are bi-interpretable, with both round trips, on all formulas. |
| `validated_core`, `validated_presentation`, `checked_refinement` | Their results concern Python programs; the rule basis is unchanged. |
| `scalar_uniqueness` | Proved for the ordinary theory: `tur_iff_teq` (`UrQuotient` … `UrReflect`) says that `T_UR`, `T_eq` with induction for literal equations replaced by uniqueness of iteration, derives the same sequents as `T_eq`; the converse direction follows the report: the predecessor from the modified ramp, truncated subtraction, the accumulator, commutativity of the maximum and the reflection `Δ`, then zero induction on `Δ(s(n), t(n))`. The rule is also a derived rule of the kernel (`NPrf.uniq`). The native form, `U` with `UR` in place of `QI` (`kern:thm:urnative`), is not formalized. |
| `clausal_canonical` | Not formalized: it is stated on the canonical recursor syntax with clause contexts. |
| `computational_equality`, `equality_from_iteration` | Proved: the six-rule calculus is `EPrf`, with `eprf_iff_nprf` and `eprf_iff_iprf` (`NativeEval`). Eval has the two cases of `equality_from_iteration` as constructors; the third case of `computational_equality` is the derived rule `EPrf.evalId`. The zero-normal companion of `equality_from_iteration` is proved as well (`NativeZeroEval`): `ZEPrf` has its six rules, with the single rule UE for arithmetic and equality and the single introduction with the literal test at canonical witnesses, and `zeprf_iff_nprf : ZEPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`. The missing introduction by cases of an equation at the witness `0` is derived as in `NativeOneIntro`, with the zero-normal term `I(S 0, 0; u.0)` as the alias of `0`. |
| `clause_guards` | Proved: its calculus is `KPrf` (`kprf_iff_nprf_of_qfree`, `kprf_iff_nprf`, `KPrf.subst`; `NativeClausalDiagonal`), which was written here before the package arrived. |
| `mirror_core` | Proved: its six-rule calculus is `M6Prf` (`m6prf_iff_nprf`), over the seven-rule `MiPrf` (`miprf_iff_nprf`; `NativeMirror`). Because the mirror shape can be created by a substitution, the structural rules are weakening, injective renaming and cut; progress for an arbitrary equation uses the lift `s = sel(y, s, t)`. |
| `seed_evaluation` | Proved, for its arithmetic and equality interface: `NVPrf`, with `nvprf_iff_nprf`, `NVPrf.normal` and `nvprf_iff_pra` (`NativeZeroSeed`), with the kernel's two introductions and `Q` in place of clause contexts. |
| `clause_contexts` | Proved: its four schemes with the reflexivity clause are `ZVPrf`, with `zvprf_iff_zcprf` and `zvprf_iff_nprf` (`NativeZeroClausal`). |
| `witness_discharge` | Proved, for the kernel: `NMPrf` is the kernel on full normal forms with Name in place of transport and DE (six rules), and `nmprf_iff_nprf` (`NativeWitnessDischarge`). The package's own form is proved as well: `WDPrf` has clause contexts, the fixed reflexivity clause and the three families Use, Intro and Name, and `wdprf_iff_nprf` proves it equivalent to the kernel on `Q`-free forms in full normal form (`NativeNameClauses`). The proof translates the five-rule calculus `N5Prf`; weakening and renaming of `WDPrf` are direct inductions. |
| `inferred_witness`, `deterministic_opening`, `first_instance`, `clause_discharge` | Proved, for the kernel: the opening at the witness read off the rows `B(b, 0)` and `B(b, 1)` of the normalized matrix, in place of DE, is `FOPrf`, with `foprf_iff_nprf` (`NativeInferredWitness`). The form with clause contexts, the three families Use, Intro and Open and the reflexivity clause is proved as well: `OCPrf` and `ocprf_iff_nprf` (`NativeOpenClauses`). It has no transport rule; transport comes from a packet on which Open selects the target, and the kernel's DE is translated under the substitution of the selected witness. That is the rule of `inferred_witness` and `deterministic_opening` (the clause is opened at the selected witness and the goal is unchanged). `first_instance` and `clause_discharge` instead open at the fresh variable and substitute the selected witness in the exported formula; that is `XCPrf`, with `xcprf_iff_nprf` (`NativeExportClauses`). There the ordinary elimination of `D` is a derived rule, and the proof is a rule-by-rule translation of `F6Prf`. |
| `substitutive_discharge` | Proved, for the kernel: its discharge rule in place of transport and DE is `SDPrf`, with `sdprf_iff_nprf` (`NativeSubstitutiveDischarge`). The package's four families are stated on the canonical recursor syntax with clause contexts, which is not formalized. |
| `prefix_clauses` | Its representation is proved: `NFm.Pre k A` says that `A` is `k` binders `D` followed by one equation; a formula has that form exactly when it is `Q`-free (`NFm.qfree_iff_pre`), `k` is unique (`NFm.Pre.unique`) and unchanged by substitution (`NFm.Pre.subst`), and from `Q`-free assumptions `VPrf` derives only such formulas (`VPrf.pre`, `NativePrefix`). The calculus of the package is `VPrf` on that representation. Its second theorem, on clauses without an antecedent field, is not formalized. |
| `uniform_binding` | Not formalized: the counter-aware recursor syntax. |
| `parameter_substitution` | Proved, for the equality rule: `PPrf` is the kernel with transport replaced by Param, and `pprf_iff_nprf` (`NativeParameter`). The package's five instruction families combine it with clause contexts and the witness-tested single introduction, which are not formalized together with it. |
| `variable_substitution` | Proved, for the kernel: `VSPrf` is the kernel on full normal forms with the rule `x = t`, `u = v` ⊢ `v = u[t/x]` in place of transport, and `vsprf_iff_nprf` (`NativeVariableSubstitution`). Transport is recovered by the two-row naming packet (`VSPrf.packet`). The restriction of the source to the newest variable is `V0Prf`, with `v0prf_iff_nprf` (`NativeNewestVariable`): the same proof applies, because the packet substitutes only for the witness it has just opened and no derivation is renamed. The clausal five-rule form is `VCPrf`, with `vcprf_iff_nprf` (`NativeVariableClauses`): the six-rule calculus `F6Prf` is translated under an arbitrary renaming, a hypothesis being represented by its assumption clause or, for `Q_y B`, by the closure clause; premises needed under further variables come from the induction hypothesis at a shifted renaming, which is the package's protected translation. |
| `uniform_step` | Proved: its arithmetic and equality interface on zero-normal terms is `NSPrf` (`nsprf_iff_nprf`, `NSPrf.normal`, `nsprf_iff_pra`; `NativeZeroStep`), with the kernel's two introductions and `Q` in place of clause contexts. On the unnormalized syntax the rule Step is the constructor `evalSucc` of `EPrf` and `SPrf`. |
| `uniform_clauses` | Proved: its calculus is `VPrf`, with `vprf_iff_cprf` and `vprf_iff_nprf_of_qfree` (`NativeUniformClauses`). |
| `deterministic_specialization` | Proved, for the kernel: QE at a variable or at the numeral `1` derives the same sequents (`vqprf_iff_nprf`, `NativeVariableQE`), and QE at variables alone does not (`vqprf_var_incomplete`). The package's own form, on zero-normal terms with clause contexts and the positional choice of the target (the newest clause at `1`, an older one at the newest eigenparameter), is not formalized; that choice is not stable under renaming, and the package handles it by regenerating premise proofs. |
| `clausal_single_evaluation` | Proved: its calculus `C5` is `ZCPrf`, with `zcprf_iff_nprf` and `zcprf_iff_nprf_of_qfree` (`NativeZeroClausal`). Completeness is by normalizing derivations of `CPrf`. |
| `full_normalization`, `computation_normal` | Proved: the normalizer of both computations is `Tm.full` (`FullNormalization`), defined by evaluation, so that totality and uniqueness of normal forms need no proof and the coherence with substitution is `Tm.full_subst_congr`; the kernel without computation rules is `FNPrf` (`fnprf_iff_nprf`, `NativeFullNormal`), and the packages' six-rule calculus with the single witness-selected introduction is `F6Prf` (`f6prf_iff_nprf`, `NativeFullSix`). The repair of case introduction at a witness that normalizes to `0` is `F6Prf.dIZero`; it differs from the packages' compound envelope. |
| `counter_evaluation` | Not formalized: the counter-aware recursor syntax. |
| `raw_clausal`, `reduced_clause_calculus`, `clausal_two_case`, `rootfree_clausal` | Proved, for the raw calculus with the two-case Eval: `CPrf`, with `cprf_iff_nprf`, `cprf_iff_nprf_of_qfree` and `CPrf.qfree` (`NativeClausal`). Completeness is by translating the six-rule calculus `EPrf` rule by rule. The zero-normal clause calculus is `ZCPrf` (`NativeZeroClausal`). |
| `reflexive_base` | Proved: its six-rule calculus on zero-normal terms is `NRPrf`, with `nrprf_iff_nprf`, `NRPrf.normal` and `nrprf_iff_pra` (`NativeZeroReflexive`). Its raw seven-rule variant is proved as well (`NativeRawReflexive`): `RRPrf` has ordinary substitution and one introduction whose mode is progress exactly when the zero instance `B(t, 0)` of the matrix is literally `r = r`; `rrprf_iff_nprf : RRPrf Γ A ↔ NPrf Γ A`. The test is not stable under substitution, so the structural rules are weakening, injective renaming and cut, as for `mirror_core`; progress for an arbitrary equation uses the package's asymmetric lift `sel(y, t, s) = sel(0, t, s)` and its two decoder equations. |
| `zero_normal` | Its normalization layer is adopted as `ZeroNormalization`: the delivered module compiled unchanged. On top of it `NativeZeroNormal` proves the deletion of the zero computation rule for the kernel (`nzprf_iff_nprf`, `NZPrf.normal`, `nzprf_iff_pra`), with the kernel's two introductions and unrestricted sources. A six-rule form on zero-normal terms with a single introduction is proved as `NRPrf`, with the mode test of `reflexive_base` in place of the test on the witness. |
| `diagonal_guard` | Proved: its calculus is `GPrf`, with `gprf_iff_nprf`, `gprf_iff_iprf` and substitution by direct induction (`NativeDiagonal`). Progress for an arbitrary equation is recovered by a shorter argument than the report's: no implication between equations and no substitution into the step premise. The equivalence uses neither `Classical.choice` nor the bi-interpretation. |
| `template_free` | Proved, for the equality rule: `TPrf` is the kernel with transport replaced by the replacement rule, and `tprf_iff_nprf` (`NativeTemplateFree`). The package's seven-rule form combines it with the witness-tested single introduction, which is not combined here. |
| `target_closure` | Its calculus and its comparison theorem are proved (`NativeTargetClosure`). `TQPrf` has the rules of `RPrf` with the elimination `Q_y B`, `B(δ_B(t))` ⊢ `B(t)`. `tqprf_iff_rprf : TQPrf Γ A ↔ RPrf Γ A`: a step of `TQPrf` is the orbit elimination with the initializer `1`; a target that is not a successor is the orbit elimination from `0`, with the redex removed by the Leibniz rule; conversely the orbit elimination at an equation is an equation induction inside `TQPrf` (`TQPrf.orbit`), whose own induction uses the target `I(0, t; u.0)`. Hence `tqprf_emb_iff`, `tqprf_iff_rd` and `tqprf_consistent`. The package's second part, a smaller checker for an existing theory, is not a statement about a calculus. |
| `initializer_equality` | Proved, for its equality rule (`NativeInitializer`). The package is stated on zero-normal iterator terms, not on another term syntax. `NIPrf` has, in place of transport, the rule Seed: from `s = t` and `C(c, s, h) = r` infer `C(c, t, h) = r`, where `C(0, a, h)` is `a`. `niprf_iff_nprf : NIPrf (Γ.map fnf) (fnf A) ↔ NPrf Γ A`. At the counter `0` the rule replaces at the root, which gives reflexivity from one successor computation, symmetry and transitivity; at the counter `1` it applies any template. The package's sixth-rule count uses the single introduction; `NIPrf` keeps the kernel's two introductions (seven rules). |
| `scope_kernel` | Not formalized: it concerns Python programs, and its research notes are a model and an unfinished argument. |
| `canonical_recursors` | Not formalized. It is a different term language (a recursor whose seed is a successor, with a canonical grammar and normalizing substitution), so it would need its own syntax, its equivalence with the raw calculus and a bi-interpretation with iPRA. |
| `witness_rule` (first delivery) | Proved: `wprf_iff_nprf`. The kernel keeps two introductions, because the single rule is not stable under substitution by a direct induction (a substitution can turn a witness into the literal `0`). |
| `direct_closure`, `direct_closure_qprogress` | Adopted: `qIInd` is the kernel's progress rule. The delivered migration patch compiled as written. |
| `source_dispatch` | Proved twice: `zprf_iff_nprf` for its own uncrossed rule, and `oprf_iff_nprf` for the kernel's rule, where it needs no induction. The kernel keeps unrestricted sources, because substitution into derivations (`NPrf.subst`) is not admissible in the restricted calculus. |
| `reversal_core` | Adopted as `NativeReversal`: the delivered module compiled after four typed-target fixes (`Reversal.rprf_iff_nprf`, `reversal_iff_pra`, `pra_iff_reversal`). |
| `guarded_source` | Its key lemma is proved: the class `ZKernel` has no logical rule, only equation induction, and `ZKernel.trF` recovers unrestricted transport from it. Its guarded public language is formalized in the common form of `NativePublic` (see `protected_core` below). |
| `deterministic_auxiliary`, `guarded_orbit` | Their aim, source selection together with a root-determined introduction, is proved on the full native language as `mprf_iff_nprf`. The guarded public language is proved in a common form (`NativePublic`, `pgprf_pub_iff`); their auxiliary formulas are not formalized. |
| `protected_core` | Proved, in the native language (`NativePublic`). `PGPrf` is the kernel with the root-determined introduction and with transport at iterator sources only; `NFm.pub .gate` puts every equation under the closure of its gate, so that every atomic matrix is guarded and the two sides of an opened gate are iterators; `NFm.pub_guarded`, `NEquiv.pub`, and `pgprf_pub_iff .gate : PGPrf (Γ.map pub) (pub A) ↔ NPrf Γ A`. The proof uses neither `Classical.choice` nor the bi-interpretation. The package's grammar, the paired binder over guarded equations with `Q` only in contexts, is reached by `NFm.pubD` (`NativePublicD`, `pgprf_pubD_iff`, `NFm.pubD_noQ`). Remaining differences from the package: equations at the root are gated, not wrapped as `W(s) = W(t)`; the certificate format is not modelled. |
| `mirror_guard` | Proved, in the native language (`NativePublic`): the one-sided guard `s = I(w, s; u.t)` is the gating `Gating.mirror`, every atomic matrix of a translated formula is mirrored (`NFm.pub_mirrored`), and `pgprf_pub_iff .mirror : PGPrf (Γ.map pub) (pub A) ↔ NPrf Γ A`, with the root-determined introduction and with transport at iterator sources only, which is stronger than the package's exclusion of the literal `0`. An opened mirror gate `s = J`, `J = I(S 0, s; u.t)`, gives `J = s` and `J = t`, hence the wrapped equation. The same differences from the package as for `protected_core` apply. |
| `guarded_core` | Its aim, one root-determined introduction, is reached without changing the formula language by `wprf_iff_nprf`. Its own route through guarded atomic matrices is proved in the common form of `NativePublic` (`pgprf_pub_iff`), with `Q` kept as a formula; clause contexts in place of `Q` are not formalized. |
| `scope_and_closure` | Its checker results concern Python programs. Its mixed closure is proved (`NativeMixedClosure`): `MCPrf` is the uniform calculus with transport in an arbitrary formula template as its primitive equality rule, and `mcprf_iff_rprf : MCPrf Γ A ↔ RPrf Γ A`, since that transport is a derived rule of `RPrf`. Hence `mcprf_iff_rd`, `mcprf_emb_iff` and `mcprf_consistent`. Its obstruction note is proved too (`ZeroSeedObstruction`): in a term language whose recursor has its seed fixed to zero, even with an update that sees the counter, every term denotes a function that is nondecreasing in each variable (`ZTm.mono`), so no term is the zero test (`ZTm.no_zero_test`), while `sel(x, 1, 0)` of the kernel's language is (`Tm.val_zf`). The statement is about denotations in the natural numbers only. |
| `deterministic_introduction` | Proved, for the kernel, in the form with a free choice of the variable: `DNPrf` has DI at a variable and the naming scheme `D_{x,y} (sel(y, a, x) = a)` as an axiom, and `dnprf_iff_nprf : DNPrf Γ A ↔ NPrf Γ A` (`NativeNamedWitness`). The package's naming matrix `C(y, 0, x) = C(y, 0, r)` is replaced by the alias matrix `sel(y, a, x) = a` of `NativeParameter`, which needs one successor computation in place of reflexivity. The steps are the package's: name, open, introduce at the name, transport. Not formalized: the deterministic selection (the newest parameter, `0` in an empty scope, priority for a literal naming matrix) and the structural theorem it needs, weakening by renaming an old selection anew; clause contexts and the guarded public language; the checker measurements. Without the scheme each shape of witness alone is incomplete (`dwprf_zero_incomplete`, `dwprf_var_incomplete`). |
| `one_body` | Proved: its calculus is `OBPrf`, with `obprf_iff_nprf`, `obprf_unQ_iff_nprf` and `obprf_iff_cprf` (`NativeOneBody`). The rules are the package's: atomic reflexivity, the two cases of Eval, Use, Open and Intro with the witness-selected mode, on contexts of single bodies. Soundness reads a body `B` as `Q B`. Completeness is the package's translation of `CPrf` by the origin of each clause occurrence (`Org`, `CPrf.toOB`), with conversion and access proved in the order `L_0, H_0, L_1, H_1, …` as one induction on the number of binders (`OBPrf.conv`, `OBPrf.acc`). One difference: the gate at `0` is derived directly (`OBPrf.gtZero`), not by conversion from deep reflexivity. The checker measurements are not reproduced. |
| `evaluation_discharge` | Proved, for the raw calculus: its three families are `E3Prf`, with `e3prf_iff_vprf` on every clause context and `e3prf_iff_nprf_of_qfree` (`NativeEvalDischarge`). The evaluation step is the relation `Rho`, the graph of the package's `ρ`, proved functional and total. Both translations are the package's; the one from `VPrf` carries a renaming and a context extension through the induction, where the package first proves weakening and injective renaming. Not formalized: the zero-normal companion with SeedEval, and the checker measurements. |
| `parameter_intro` | Not formalized: it is stated on the counter-aware recursor with full normalization. Its introduction without a witness is the subject of `NativeNamedWitness` and `NativeWitnessShape`. Its naming theorem proves `D_{x,u} (C(u, 0, x) = C(u, 0, t))` with variables as the only witnesses, by cases on `y` in a formula that mentions a predecessor `P(y)`: in the successor case the witness is the case variable `z`, and `z = P(S z)` holds by normalization. On iterator terms no term has `P(S z) = z` by computation, so the argument does not transfer as it stands. What does transfer is proved: for the kernel with variables (and `0`) as the only witnesses, completeness is equivalent to the derivability of those names (`dwprf_complete_iff_names`). |
| `uniform_recursion` | Not formalized: its terms are variables, `0` and the counter-aware recursor `R(n, a; i, u.h)`, with the successor defined as `R(0, a; i, u.0)`. It needs its own syntax with a normalizer and a bi-interpretation with the iterator terms, like `uniform_binding` and `counter_evaluation`. Its three families Use, Close and Name are, by its own account, those of the control it is measured against (`inferred_witness`) on that syntax. |
| `newest_parameter`, `no_witness`, `parameter_witness`, `uniform_raw` | Their common theorem is proved for the kernel, with a free choice among `0` and the variables: `dwprf_iff_nprf : DWPrf true true Γ A ↔ NPrf Γ A` (`NativeWitnessComplete`). Their audit of the predecessor is proved as stated: `EqPrf.pred_succ` and `EqPrf.pred_zero` in a calculus of equations with hypothesis, the two computations, one-template transport and equation induction only (`EqPred`), each Boolean split replaced by an equation case. The names follow the coverage packet of the packages: the name of `P(y)` by cases, used at `S t`. Not formalized: the deterministic selection (always the newest parameter, `0` in an empty scope) with its regeneration of proofs under scope extensions; the seven-rule diagonal variant, the one-bit clause calculus and the guarded calculus with that selection; the checker measurements. |
| `conditional_copy`, `single_constructor` | Not formalized: both are stated on the counter-aware recursor on normal forms, a term syntax that is not formalized here. |
| `orbit_closure` | Its rule Orbit, in native form, is a derived rule of the kernel: `NPrf.orbit` concludes the closure `Q_y (f(y) = I(y, f(0); u.h))` from `f(S z) = h(f(z))`, with no target term, and `NPrf.uniq` is now `NPrf.orbit` followed by `QE` (`NativeUniqueness`). Not formalized: the converse (Orbit recovers equation induction), successor-only uniqueness, the translator and the audit. |
| `progress_independence`, `orbit_closure`, `crossed_uniqueness`, `inferred_major`, `smaller_envelope`, `checked_presentation`, `context_phase`, `frontier_review` | Filed on 2026-11-12; the comparison with the Lean development is in progress. `progress_independence` answers further question 1 in writing (QI by progress is independent, by a tower of ultrapowers); it is not formalized. |
| `register_graph` | Not formalized. It is a different term language (`J` with two bound variables) over ordinary logic, so it would need a second bi-interpretation with iPRA from scratch. |

### Further questions

Questions that this work raised and did not settle. None of the statements
marked as conjectures is proved here.

1. **Is the progress rule independent?** Seven of the eight rules of the
   kernel are independent (`NativeModels`). For QI by progress the method of
   readings over the natural numbers cannot work: `Sem.Sound.qIInd_of` proves
   that the conditions for DI and DE already imply the condition for QI there.
   A countermodel must have nonstandard numbers. It can have no cycle of the
   successor: from `S c = c` the kernel without QI derives `0 = 1`, by the
   iterator of `u ↦ sel(u, 1, 0)` at the count `c` and three equations proved
   by cases (`NoInd.no_succ_fixed`, `NativeNoFixedPoint`). Since
   `zf (zf (zf y)) = zf y`, the same derivation excludes every cycle of odd
   length (`NoInd.no_odd_cycle`). Cycles of even length need a counter of
   another period, whose behaviour would itself have to be established
   without induction; that is not formalized. So, granting that, its
   nonstandard part consists of
   chains infinite in both directions, and every step term definable with
   parameters needs an orbit infinite in both directions along each chain. An
   ultrapower with the internal iterator has such orbits and satisfies
   induction; the open point is a structure that has the orbits and refutes an
   instance of progress, for example `Q_y (I(y, 0; u.u) = 0)`. The term model
   of full normal forms in one variable refutes that instance and satisfies
   both computation equations, but it has elements that are neither `0` nor a
   successor, so DI by cases is not sound in it.
2. **How far can the witness of DI be restricted?** Settled for the shape
   of the witness: the literal `0` and variables are enough
   (`dwprf_iff_nprf`, `NativeWitnessComplete`), and neither alone is
   (`dwprf_zero_incomplete`, `dwprf_var_incomplete`). The predecessor that
   the argument needs is derived in a calculus of equations only
   (`EqPrf.pred_succ`). Still open in Lean: the deterministic choice of the
   packages, the newest variable or `0` in an empty scope, which is not
   stable under weakening. The rest of this item is the analysis that
   preceded the proof. QE needs only a variable
   or the numeral `1` as its target (`vqprf_iff_nprf`), and a variable alone is
   not enough (`vqprf_var_incomplete`). For DI each of the two shapes alone
   is not enough (`dwprf_zero_incomplete`, `dwprf_var_incomplete`,
   `NativeWitnessShape`). With the axiom scheme that every term has a name,
   DI at a variable is enough (`dnprf_iff_nprf`, `NativeNamedWitness`); the
   question is whether that scheme is derivable, and it is exactly that:
   with variables (and `0`) as the only witnesses, the calculus is complete
   if and only if it derives `D_{x,y} (sel(y, a, x) = a)` for every term `a`
   (`dwprf_complete_iff_names`). `parameter_intro` derives the names on the
   counter-aware recursor, where a predecessor computes. The analogous positive
   statement for DI is a
   conjecture: DI by cases at the literal `0` or at a variable is enough. A
   route: prove `Q_y D_{x,y'} (sel(y, 0, S x) = y)` by cases with the
   witnesses `0` and the fresh variable, instantiate at `y = S t`, and use the
   injectivity of the successor to name `t` by a variable. It needs the
   predecessor equation `pred (S z) = z` inside the restricted calculus.
   The restricted calculus is closed under renaming but not under
   substitution, so universal generalization is not available in it as it is
   in the kernel: a derivation of `F(w)` that introduces at the variable `w`
   gives no derivation of `F(S z)`. In particular the shorter argument
   "under `w = t` introduce at `w`, then close over `w` and instantiate at
   `t`" fails: the closure over `w` would have to be proved by cases, and at
   `w = S z` no admissible witness is equal to `t`. Whether the restricted
   calculus derives, say, `∃x (x = S 0)` in the empty context is the test
   case; the route above derives it only through the predecessor.
   Three observations, none of them formalized. (a) In the main chain the
   derived rules of the kernel use DI at `0` or at a variable everywhere
   except in `NPrf.exI` (and so in `orI₂`, which is `exI` at `1`) and in
   `NPrf.dI`; but they instantiate derivations by substitution throughout.
   (b) The restricted calculus has implication, cases on a compound formula
   (DI at the dummy witness `0`, then DE and QE) and so a hypothetical split
   of a term into `0` and a successor, without disjunction; the predecessor
   of `T_eq` uses coverage only through such splits. So the conjecture
   reduces to redoing that arithmetic inside the restricted calculus. (c) In
   a reading in which variables range over a subset `U` of the values of
   terms, the soundness of DI and of QI needs every value to be `0` or the
   successor of an element of `U`. With an injective successor that omits
   `0` this forces `U` to be everything, so a reading of that kind that
   refutes the conjecture must give up one of the two.
3. **Substitution for a variable on raw terms.** On full normal forms,
   substitution for a variable is the only equality rule needed
   (`vsprf_iff_nprf`). On raw terms the rows of the naming packet are not
   literal, and Param, which also joins two equations at the root, is proved
   sufficient (`pprf_iff_nprf`). Settled for open sequents in the article
   (chapter "Computation, equality and normal forms", from
   [`head_conversion`](../../Artifacts/head_conversion/)): on raw terms substitution
   for a variable alone, without joining, is strictly weaker; a reading in
   which values carry a colour separates `I(0,x;u.u) = y ⊢ x = y`. Open: the
   reading validates every theorem in the empty context, so whether those
   calculi derive all theorems of the kernel is not settled. Not in Lean.
4. **The newest variable.** Settled: `variable_substitution` restricts the
   source of its rule to the newest variable, and `v0prf_iff_nprf` proves that
   restriction sufficient on full normal forms. The rule is not stable under
   renaming, but the proof never renames a derivation.
5. **The progressive reading of `Q`.** In `uniform_progress`, and by its
   description in `target_closure`, `Q_y E` for a literal equation `E` means
   `∀y (E(y) → E(S y))`. Soundness of the seven uniform rules for that reading
   is proved (`RPrf.toNPrf`, `rprf_sound_pra`, `rprf_consistent`), and so is
   the recovery of equation induction inside the calculus (`RPrf.eqInd`). Settled:
   the kernel embeds faithfully (`rprf_emb_iff`), the reading is faithful
   (`rprf_iff_rd`), and both formula round trips are proved
   (`NEquiv.rd_emb`, `REquivIn.emb_rd`). The calculus of `target_closure` is
   proved equivalent to `RPrf` on the same formulas (`tqprf_iff_rprf`), so
   the same results hold for it.
6. **Other term syntaxes.** `canonical_recursors`, `clausal_canonical`,
   `counter_evaluation`, `uniform_binding`, `substitutive_discharge` in its
   own form, and `register_graph` are stated on recursors with a counter or
   with a successor seed. Each needs its own syntax and a bi-interpretation
   with the iterator terms. (`initializer_equality` was listed here by
   mistake: it is on zero-normal iterator terms, and its rule is proved,
   `niprf_iff_nprf`.) The rule of `counter_evaluation` puts the equation in
   the counter and needs a body that sees the counter, so it has no analogue
   on iterator terms.
7. **The clausal presentations.** Settled: on full normal forms the clausal
   forms of `witness_discharge` (`WDPrf`), of `inferred_witness` and
   `deterministic_opening` (`OCPrf`), of `first_instance` and
   `clause_discharge` (`XCPrf`), and of `variable_substitution` (`VCPrf`)
   are proved equivalent to the kernel.
8. **A shorter proof of the equivalence.** The main chain is 4,872 lines. A
   dependency-closure computation shows that it contains nothing that the end
   results do not use. Three designs fix most of its size, and no shorter
   replacement for any of them is known: the predecessor of `T_eq` from
   iteration alone (parity, a ramp with residues modulo three, a factor map, a
   comparator, a saturating counter); the conjunction of two formulas through
   a parity; and the selector between two formulas by a double recursion on
   their binders. On the iPRA side the extensionality of the simulated
   iterator (`ToPRA.iterSym_ext`) and the round trip of primitive recursion
   are both instances of the uniqueness of primitive recursion
   (`ToPRA.prec_uniq`), as their `T_eq` counterparts are instances of
   `Q.prc_itG`.
9. **Is the public language necessary?** Settled: yes. `PGPrf` is equivalent
   to the kernel on translated sequents (`pgprf_pub_iff`) and strictly weaker
   on arbitrary ones: `x = y, y = z ⊢ x = z` between variables is not
   derivable in it (`pgprf_not_trans`, `pgprf_strictly_weaker`). The
   invariant that covers `QE`, `DE` and the introduction is semantic. A value
   is a number with a colour; a variable may hold any value, every other term
   has an ordinary number as its value, bound variables range over ordinary
   numbers, and an equation holds by number or by adjacent colours. A matrix
   that holds by colours does not depend on its bound variables, so closures
   over it hold trivially (`Colour.T_Q_eq`) and compound formulas do not see
   colours (`Colour.T_recolor`). For the weaker source restriction of the
   packages (no literal `0`), and for no restriction of the sources at all,
   transitivity is derivable but the answer is the same for a different
   reason: the root-determined introduction does not give the introduction
   by cases of a raw equation (`rdprf_not_cases`, by the progressive reading
   over the natural numbers). In the other direction, restoring both
   introductions of the kernel does not restore transitivity
   (`tiprf_not_trans`, `NativeIteratorSource`).

Build with one module per invocation, for example

    $env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '0'
    lake build +ConciseIPRA.NativeBiInterpretation
