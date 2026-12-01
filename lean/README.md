# Stochastic homogenization in strongly connected sets — formalisation Lean 4

Formalisation Lean 4 / Mathlib de l'article

> O. Anza Hafsa, M. L. Leghmizi, J.-P. Mandallena,
> *Stochastic homogenization of nonconvex singular integrals in strongly connected sets*.

La numérotation (énoncés et équations) est celle de la version finale de l'article,
[`paper/main.pdf`](../paper/main.pdf) (source [`paper/main.tex`](../paper/main.tex)).

Le projet s'appuie sur la bibliothèque
[`calcvar-lab/homogenization-beyond-convex-growth`](https://github.com/calcvar-lab/homogenization-beyond-convex-growth)
(dossier `lean/`, espace de noms `Homogenization`), dont il reprend les conventions :
`Sp N = Fin N → ℝ` (norme sup), `Mat m N`, les cubes `cube ρ x`, les espaces `W1p` et `W1p0`.

## État actuel

Tous les résultats ci-dessous sont **démontrés**, sans `sorry` ni `axiom`, et ne dépendent que
des axiomes standard `propext`, `Classical.choice` et `Quot.sound`
(voir `scripts/CheckAxioms.lean`). Les théorèmes principaux, avec les seules hypothèses de
l'article, sont dans `Final.lean`, `FinalWhom.lean`, `Prop211Full.lean`, `Coro51Full.lean` et
`Prop317Full.lean` (voir « Théorèmes complets »).

Les noms de fichiers et de déclarations (`Lemma313.lean`, `prop316_bounds`, …) datent d'une
version antérieure de l'article et n'ont pas été renommés ; seule la colonne « Article » fait foi.

### Section 2 : ensembles fortement connexes et Γ-convergence

| Article | Déclaration Lean | Fichier | Statut |
|---|---|---|---|
| Condition $(C_1^\omega)$ (densité), (2.1) | `StochHomog.HasDensity` | `StrongConnectedness.lean` | définition |
| Condition $(C_2^\omega)$ (extension (2.2), localité (2.3)) | `StochHomog.HasLocalExtension`, `StochHomog.IsExtension` | `StrongConnectedness.lean` | définition |
| Lemme 2.2 (densité de Khruslov–Marchenko), (2.4) | `StochHomog.km_density` | `DensityKM.lean` | **prouvé** |
| Définition 2.4 (convergence $L^p(O_\varepsilon,O)$) | `StochHomog.LpConv` | `StrongConnectedness.lean` | définition |
| Lemme 2.5 (unicité de la limite) | `StochHomog.LpConv.unique` | `StrongConnectedness.lean` | **prouvé** |
| Définition 2.6 (forte connexité) | `StochHomog.IsStronglyConnected` | `StrongConnectedness.lean` | définition |
| Théorème 2.7 (compacité) | `StochHomog.compactness` | `Compactness.lean` | **prouvé** |
| Lemme 2.8 (Poincaré dans $O_\varepsilon\cap Q$), (2.10) | `StochHomog.poincare_perforated'` | `PoincareOne.lean` | **prouvé** |
| Inégalité de Poincaré (2.11) dans un cube, constante 1 | `StochHomog.poincareCube_one` | `PoincareOne.lean` | **prouvé** |
| Définition 2.9 (Γ-limites, à ω fixé) | `StochHomog.GammaLiminfOe`, `GammaLimsupOe`, `GammaConvergesOe` | `StrongConnectedness.lean` | définitions + `gammaConvergesOe_iff` |
| Remarque 2.10 : Γ-liminf et Γ-limsup s.c.i. pour $L^p(O)$ | `StochHomog.GammaLiminfOe_le_liminf`, `StochHomog.GammaLimsupOe_le_liminf`, `StochHomog.gammaLimit_lsc` | `RemarksExtra.lean`, `GammaLsc.lean`, `Prop316ii.lean` | **prouvé** |
| Proposition 2.11, étape 1 : (2.18) moyennes et (2.21) termes linéaires | `StochHomog.tendsto_meanOn`, `StochHomog.tendsto_lin` | `Minimization.lean` | **prouvé** |
| Proposition 2.11, étape 2 : (2.26) estimation de $\Vert u\Vert_{L^p(O_\varepsilon)}$ | `StochHomog.coercive_estimate` | `MinimizationAux.lean` | **prouvé** |
| Proposition 2.11, étape 2 : (2.27) minoration de $F_\varepsilon$ | `StochHomog.energy_lower` | `Prop211.lean` | **prouvé** |
| Proposition 2.11, compacité et identification de la limite | `StochHomog.exists_subseq_of_energy_le`, `StochHomog.identify_limit` | `Prop211.lean` | **prouvé** |
| **Proposition 2.11** ($\theta_\varepsilon\to\theta$) | `StochHomog.tendsto_thetaE` | `Prop211.lean` | **prouvé** |
| **Proposition 2.11**, énoncé complet (suites minimisantes relativement compactes, points d'adhérence de moyenne $\kappa$ réalisant le minimum $\theta=\lim\theta_\varepsilon$) | `StochHomog.prop211_complete` (avec `theta_lt_top`, `Ilim_addConst_le`) | `Prop211Full.lean` | **prouvé** |
| Proposition 2.13 (Γ-limites et relaxation) | `StochHomog.GammaLiminfOe_relaxed`, `GammaLimsupOe_relaxed`, `gammaConvergesOe_relaxed_iff` | `Relaxation.lean` | **prouvé** |
| Inégalité Γ-liminf le long des suites $\varepsilon_n\to0$ | `StochHomog.le_liminf_of_seq` | `GammaSeq.lean` | **prouvé** |

### Section 3.1 et section 4 : les deux théorèmes de Γ-convergence

| Article | Déclaration Lean | Fichier | Statut |
|---|---|---|---|
| (1.1) $I_\varepsilon$ ; (1.4) $\mathpzc H^\rho[W;O_\varepsilon]$ | `StochHomog.intEnergy`, `StochHomog.Hrho`, `StochHomog.HlowerLim`, `StochHomog.HupperLim` | `Envelope.lean` | définitions |
| Proposition 3.1, étape 1 (localisation) | `StochHomog.lowerBound_seq` | `Prop31.lean` | **prouvé** |
| Proposition 3.1, étape 2 (découpage de De Giorgi, (4.17)–(4.20)) | `StochHomog.slicing` | `Slicing.lean` | **prouvé** |
| Proposition 3.1, fin de l'étape 2 : (4.13) au point $x_0$ | `StochHomog.pointwise_bound` | `Prop31.lean` | **prouvé** |
| **Proposition 3.1** (inégalité Γ-liminf) | `StochHomog.gammaLiminf_ge` | `Prop31.lean` | **prouvé** |
| Proposition 3.2, étape 1 : $\mathrm m^{\omega,\varepsilon}_u$ (4.23), $\overline{\mathrm m}^\omega_u$ (4.22) | `StochHomog.mloc`, `StochHomog.mbar` | `LocalDirichlet.lean` | définitions |
| Proposition 3.2, étape 2 : (4.25) Γ-limsup ≤ enveloppe de Vitali | `StochHomog.step2_family`, `StochHomog.gammaLimsup_le_vitaliEnv` | `Prop32.lean`, `Gluing.lean` | **prouvé** |
| Proposition 3.2, étape 3 : sous-additivité, majoration (4.37) par $\nu_u$ | `StochHomog.mbar_subadd`, `StochHomog.mbar_le_growth` | `LocalDirichlet.lean` | **prouvé** |
| Proposition 3.2, étape 3 : égalité (4.36) | `StochHomog.prop32_step3_eq` | `VitaliA9.lean` | **prouvé** (seule l'inégalité ≤ sert dans la preuve) |
| Proposition 3.2, étape 4 (troncature), (4.38) | `StochHomog.mloc_le_cutoff`, `StochHomog.limsup_mbar_ratio_le` | `Prop32Cutoff.lean` | **prouvé** |
| Remarque 4.1 (forme corrigée : $\mu^s(Q_\rho(x))/\mathcal L^N(Q_\rho(x))\to0$ p.p., d'où (4.12)) | `StochHomog.remark41`, `StochHomog.remark41_density` | `LambdaRemarks.lean` | **prouvé** |
| Remarque 4.2 (cas affine), (4.39) | `StochHomog.mloc_affine_div` | `LocalDirichlet.lean` | **prouvé** |
| **Proposition 3.2** (inégalité Γ-limsup) | `StochHomog.gammaLimsup_le` | `Prop32.lean` | **prouvé** |
| **Théorème 3.3** (Γ-convergence) | `StochHomog.gammaConverges_of_measurable` (énoncé de l'article), `StochHomog.gammaConverges`, `StochHomog.gammaLiminf_eq_gammaLimsup` | `Theorem33.lean` | **prouvé** |
| Remarque 3.4 : seule la propriété (M) de $W_\varepsilon$ est utilisée | `StochHomog.MeasurableEnough` (hypothèse de `gammaConverges`), `StochHomog.measurableEnough_of_measurable` | `Prop31.lean` | définition + **prouvé** |
| (1.3) $\mathpzc ZW$ ; Définition 3.5 (classe $\Lambda$) ; (C₆) | `StochHomog.Zenv`, `StochHomog.InClassLambda`, `StochHomog.LambdaContinuity` | `Quasiconvex.lean` | définitions |
| Remarque 3.6 (i), (ii) (forme corrigée : $\mathcal L^N(\overline{\mathpzc N})=0$ ⇒ $\lambda\in\Lambda$), (iii) | `StochHomog.remark36_i`, `StochHomog.remark36_ii`, `StochHomog.ae_continuousAt_of_inClassLambda` | `LambdaRemarks.lean`, `RelaxLower.lean` | **prouvé** |
| Remarque 3.7 (i)–(iv) (conséquences de (C₆) pour $W_\varepsilon$ et $\mathpzc ZW_\varepsilon$) | `StochHomog.remark37`, `StochHomog.remark37_all` (avec `remark37_i`, `remark37_ii`, `remark37_ii_at`, `remark37_iii`, `remark37_iv`) | `LambdaRemarks.lean` | **prouvé** |
| **Théorème 3.8** (second théorème de Γ-convergence, cas singulier) | `StochHomog.secondGammaConverges` ; complet : `secondGammaConverges_complete` | `SecondTheorem.lean`, `Final.lean` | **prouvé** |

### Section 3.2 : homogénéisation stochastique

| Article | Déclaration Lean | Fichier | Statut |
|---|---|---|---|
| Système dynamique, tribu $\mathcal I$, $\mathbb E^{\mathcal I}(X\circ T_z)=\mathbb E^{\mathcal I}(X)$ (3.21) | `StochHomog.DynSystem`, `DynSystem.invSigma`, `DynSystem.condExp_comp_T` | `Ergodic.lean` | **prouvé** |
| (H₀), Remarque 3.9 (a), (b), (c) | `StochHomog.HypH0`, `StochHomog.remark39` (avec `volume_frontier_null_of_lipschitz`), `StochHomog.remark39_b` | `HypH0.lean`, `LipschitzNull.lean`, `RemarksExtra.lean` | **prouvé** |
| Définition de $E(\omega)$, (3.2) ; de $O_\varepsilon(\omega)$, (3.3) | `StochHomog.E`, `StochHomog.Oeps` | `RandomPerforation.lean` | définitions |
| Remarque 3.10 ($E(\omega)$ ouvert, d'où $O_\varepsilon(\omega)$ ouvert ; mesurabilité de $\mathbb 1_{E(\omega)}(x)$) | `StochHomog.isOpen_E`, `StochHomog.isOpen_Oeps` ; mesurabilité dans `Lemma314.lean` | `RemarksExtra.lean`, `OepsOpen.lean`, `Lemma314.lean` | **prouvé** |
| Lemme 3.11 (a), (b), (c), (d) | `StochHomog.tendsto_volume_Blayer`, `inter_scaledE_subset_Oeps`, `Oeps_diff_scaledE_subset`, `Oeps_inter_eq` | `RandomPerforation.lean` | **prouvé** |
| Lemme 3.12 (stationnarité de $E$) | `StochHomog.E_stationary` | `RandomPerforation.lean` | **prouvé** |
| Théorème 3.13 (extension dans la cellule ; l'opérateur n'est pas supposé linéaire, comme dans l'article) | `StochHomog.citedCellExtension_of_poincareWirtinger` | `Extension.lean` | **prouvé** (voir « Résultats cités ») |
| Lemme 3.14, étape 1 (extension dans chaque cellule, (3.10)) | `StochHomog.exists_cell_extension` (avec `cell_geometry`) | `CellOperator.lean` | **prouvé** |
| Lemme 3.14, étape 2 (changement d'échelle) | `StochHomog.IsExtension.rescale` (avec `W1p.compAffine`) | `CellRescale.lean`, `CellExtension.lean` | **prouvé** |
| Lemme 3.14, étape 3 (recollement, propriété d'extension) | `StochHomog.exists_glued_extension` (avec `hasWeakGrad_glue`, `eLpNorm_sum_indicator_le`) | `CellGlueExt.lean`, `CellGluing.lean`, `CellAssembly.lean` | **prouvé** |
| **Lemme 3.14** ((H₀) ⇒ (C₂), avec $c=1$ et $C=L(\omega)^{2+2N/p}C_{H_0(\omega)}$), étape 4 (localité) | `StochHomog.lemma313_explicit` (constantes explicites, `HasLocalExtensionWith`), `StochHomog.lemma313` | `Lemma313.lean`, `StrongConnectedness.lean` | **prouvé** |
| Lemme 3.15, condition (C₁), processus $\mathcal S_E$ (3.19) | `StochHomog.lemma314_C1_of_H0` (avec `isSubadditiveProcess_SE`, `condExp_SE_cubeK`, `hasDensity_of_cubes`) | `Lemma314.lean`, `DensityCubes.lean` | **prouvé** |
| **Lemme 3.15** ((C₁), (C₂), forte connexité p.s.) | `StochHomog.lemma314` | `Lemma313.lean` | **prouvé** |
| Théorème 3.16, étape 2 : $\mathcal S^\xi$ processus sous-additif | `StochHomog.Sxi`, `StochHomog.isSubadditiveProcess_Sxi` | `HomogProcess.lean` | **prouvé** |
| Théorème 3.16, étape 2, note de bas de page : mesurabilité de $\mathcal S^\xi(A)$ | `StochHomog.aemeasurable_Sxi`, `StochHomog.Sxi_aemeasurable_of_randomIntegrand` | `SxiMeasurable.lean` | **prouvé** |
| Théorème 3.16, étape 2 : (4.48) $\mathpzc H^\rho=\mathcal S^\zeta(\varepsilon^{-1}Q)/\mathcal L^N(\varepsilon^{-1}Q)$ | `StochHomog.Hrho_eq_Sxi`, `StochHomog.eventually_Oeps_inter_cube` | `HomogScaling.lean`, `HomogLimit.lean` | **prouvé** |
| Théorème 3.16, étape 2 : estimation lipschitzienne (4.53) | `StochHomog.Sxi_le_lipMod`, `StochHomog.abs_SxiR_sub_le` | `HomogLipschitz.lean` | **prouvé** |
| Théorème 3.16, étape 2 : passage de $\QQ^{mN}$ à $\MM$, (C₅) | `StochHomog.tendsto_of_approx`, `StochHomog.HLim_eq_of_tendsto` | `HomogLimit.lean`, `HomogTheorem.lean` | **prouvé** |
| Théorème 3.16, étape 2, pour un intégrande général (utilisé pour $W$ et $\mathpzc ZW$) | `StochHomog.homog_limit` | `HomogTheorem.lean` | **prouvé** |
| **Théorème 3.16** (homogénéisation stochastique) | `StochHomog.stochasticHomogenization`, `StochHomog.Whom` ; complet : `stochasticHomogenization_of_randomIntegrand_complete` | `HomogTheorem.lean`, `Final.lean` | **prouvé** |
| Théorème 3.16 : $W_{\rm hom}(\omega,\cdot)$ continue (version continue (4.58)) | `StochHomog.homog_limit_continuous` ; complet : `Whom_continuous_complete` | `WhomContinuous.lean`, `FinalWhom.lean` | **prouvé** |
| Théorème 3.16, cas ergodique : pour p.t. $\omega$ et **tout** $\xi$, $W_{\rm hom}(\omega,\xi)=W_{\rm hom}(\xi)$ | `StochHomog.homog_limit_ergodic`, `StochHomog.WhomErg` (avec `Whom_ae_eq_of_ergodic`, `condExp_ae_eq_integral_of_ergodic`) ; complet : `Whom_ergodic_complete` | `WhomContinuous.lean`, `HomogTheorem.lean`, `FinalWhom.lean` | **prouvé** |
| **Proposition 3.17 (a)** : $c(\omega)\vert\xi\vert^p\le W_{\rm hom}(\omega,\xi)\le\beta(1+\vert\xi\vert^p)$ | `StochHomog.prop316_bounds` ; complet (a) et (b) : `prop317_complete` (avec `HupperLim_le_growth`, `lower_bound_of_gammaConverges`) | `Prop316.lean`, `SingularHomog.lean`, `WhomLower.lean` | **prouvé** |
| **Proposition 3.17 (b)** : quasiconvexité de $W_{\rm hom}(\omega,\cdot)$ (au sens de l'annexe : tout $D$, $\mathcal L^N(\partial D)=0$) | `StochHomog.prop317_b_complete` (avec `isQuasiconvex_of_quasiconvex`) ; sur le cube unité : `prop316_quasiconvex` | `Prop317Full.lean`, `Prop316ii.lean` | **prouvé** |
| Théorème 3.19, étape 1 : $\lambda_\varepsilon=\lambda(\cdot/\varepsilon)\in\Lambda$, d'où (C₆) | `StochHomog.InClassLambda.comp_smul` | `LambdaScaling.lean` | **prouvé** |
| Théorème 3.19, étape 2 : stationnarité de $\mathpzc ZW$, estimation (4.67) | `StochHomog.Zenv_stationary`, `StochHomog.citedZLipschitz`, `StochHomog.Zenv_hyps` | `SingularHomog.lean`, `CitedZLipschitz.lean`, `FinalWhom.lean` | **prouvé** |
| Remarque 3.18 (Remarque 3.7 pour $W$ sous (I₄)) | `StochHomog.remark318` | `LambdaRemarks.lean` | **prouvé** |
| **Théorème 3.19** (homogénéisation stochastique, cas singulier) | `StochHomog.stochasticHomogenizationSingular` ; complet : `stochasticHomogenizationSingular_of_randomIntegrand_complete` | `SingularHomog.lean`, `Final.lean` | **prouvé** |
| Théorème 3.19 : $W_{\rm hom}(\omega,\cdot)$ continue ; cas ergodique pour tout $\xi$ | `WhomSing_continuous_complete`, `WhomSing_ergodic_complete` | `FinalWhom.lean` | **prouvé** |
| **Remarque 3.20** : Proposition 3.17 pour le $W_{\rm hom}$ du Théorème 3.19 | `StochHomog.remark318_bounds`, `StochHomog.remark318_quasiconvex` ; complet : `remark320_b_complete` (quasiconvexité au sens de l'annexe), `remark320_complete` | `Prop316.lean`, `Prop316ii.lean`, `FinalWhom.lean`, `Prop317Full.lean` | **prouvé** |

### Section 5 : application aux contraintes de déterminant

| Article | Déclaration Lean | Fichier | Statut |
|---|---|---|---|
| Intégrande $W=\widetilde W+a\,h(\det\xi)$ (5.1), hypothèses (E₁)–(E₇) | `StochHomog.detIntegrand`, `StochHomog.HypE4`, `StochHomog.mdet` | `Application.lean` | définitions |
| Preuve du Corollaire 5.1 : (E_det) | `StochHomog.detIntegrand_le_of_det` | `Application.lean` | **prouvé** |
| Preuve du Corollaire 5.1 : (𝒵I₂) | `StochHomog.Zenv_detIntegrand_le_paper`, `StochHomog.Zenv_detIntegrand_le` | `DetFinite.lean` | **prouvé** |
| Preuve du Corollaire 5.1 : (I₄) avec $\lambda=\max\{1,1/\eta\}a$ | `StochHomog.lambdaContinuity_detIntegrand`, `StochHomog.InClassLambda.const_mul` | `Application.lean` | **prouvé** |
| Preuve du Corollaire 5.1 : (I₀), (I₁), (𝒵I₂), (I₄) | `StochHomog.detIntegrand_hyps_paper`, `StochHomog.detIntegrand_hyps` | `DetFinite.lean` | **prouvé** |
| **Corollaire 5.1** | `StochHomog.coro_5_1` (énoncé exact) et `StochHomog.coro_5_1_whom` (continuité de $W_{\rm hom}$, cas ergodique) ; plus général : `coroStochasticHomogDet_complete` ($h<\infty$ sur $\mathbb R\setminus\{0\}$ non supposé) | `Final.lean`, `Coro51Full.lean` | **prouvé** |
| **Remarque 5.2** : $h(s)=1/\vert s\vert$ vérifie (E₄) ; $W=\infty\iff\det\xi=0$ ; $I_\varepsilon(\omega,u)<\infty\Rightarrow\det\nabla u\neq0$ p.p. ; croissance $p$ de $W_{\rm hom}$ | `StochHomog.hInv_E4`, `StochHomog.detIntegrand_eq_top_iff`, `StochHomog.det_ne_zero_of_intEnergy_lt_top`, `StochHomog.coroDet_growth` | `Application.lean`, `DetFinite.lean` | **prouvé** |

### Annexe

| Article | Déclaration Lean | Fichier | Statut |
|---|---|---|---|
| **Proposition A.1 (a)** (indépendance du domaine, $D$ ouvert borné, $\mathcal L^N(\partial D)=0$) | `StochHomog.prop_A1_a`, `StochHomog.ZU_domainIndependence` (avec `ZU_le_volume_mul`, `ZU_cube_le_inv_mul`, `exists_W1inf0_copy`) | `Envelopes/FonsecaA1.lean` | **prouvé** |
| **Proposition A.1 (b)** ($\mathpzc ZL(x,\cdot)$ finie ⇒ rang-un convexe) | `StochHomog.prop_A1_b` ; aussi `citedFonsecaRankOne` | `Envelopes/FonsecaA1.lean`, `CitedFonseca.lean` | **prouvé**, sans mesurabilité de $L$ |
| **Proposition A.1 (c)** ($\mathpzc ZL(x,\cdot)$ finie ⇒ continue) | `StochHomog.prop_A1_c` ; sous croissance $p$ : `continuous_Zenv` | `Envelopes/FonsecaA1.lean`, `ZenvQc.lean` | **prouvé**, sans croissance ni mesurabilité ; « Carathéodory » pour $L$ borélien et $\mathpzc ZL$ à croissance $p$ (forme de l'article corrigé) : continuité et Corollaire A.15(a) |
| **Proposition A.1 (d)** ($D$ quelconque comme en (a), $\varphi\in{\rm Aff}_0(D)$) | `StochHomog.prop_A1_d` ; sur la cellule : `ZU_le_lintegral_Aff0` | `Envelopes/FonsecaA1.lean`, `CitedFonseca.lean` | **prouvé** |
| **Remarque A.2** ((a)–(d) pour $\widehat{\mathpzc Z}L$ ; $\widehat{\mathpzc Z}\mathpzc ZL=\mathpzc ZL$) | `StochHomog.remark_A2`, `StochHomog.remark_A2_ZaffZenv` (bibliothèque : `aff0_domainIndependence`, `Zaff_rankOneConvexOn`, `citedZaffLocLip`, `Zaff_Zaff` ; `Zaff_ZU_eq`) | `Envelopes/FonsecaA1.lean` | **prouvé** |
| Quasiconvexité (Morrey) et enveloppe quasiconvexe $\mathpzc QL$ (annexe, avant le Théorème A.3) | `StochHomog.IsQuasiconvex`, `StochHomog.Qenv` (avec `Qenv_le`, `le_Qenv`, `isQuasiconvex_Qenv`, `isQuasiconvex_iff_Qenv_eq`) | `Envelopes/Dacorogna.lean` | définitions + **prouvé** |
| **Théorème A.3** (Dacorogna : $L$ fini ⇒ $\mathpzc QL=\widehat{\mathpzc Z}L=\mathpzc ZL$) | `StochHomog.theorem_A3` (étape clé : `isQuasiconvex_of_aff`) | `Envelopes/Dacorogna.lean` | **prouvé**, sans mesurabilité ni locale bornitude de $L$ |
| **Théorème A.4** ($\mathpzc ZL$ fini ⇒ $\mathpzc QL=\mathpzc ZL$, donc $\mathpzc ZL(x,\cdot)$ quasiconvexe) | `StochHomog.theorem_A4` ; forme utilisée dans la preuve du Théorème 3.19 (sous (R₂), fonctions test de $W^{1,p}_0$) : `Zenv_mul_le_W1p0` | `Envelopes/Dacorogna.lean`, `ZenvQc.lean` | **prouvé** |
| **Remarque A.5** ($\widehat{\mathpzc Z}L$ fini ⇒ $\mathpzc QL=\widehat{\mathpzc Z}L=\mathpzc ZL$) | `StochHomog.remark_A5` | `Envelopes/Dacorogna.lean` | **prouvé** |
| Théorème A.6 (relaxation des intégrales singulières) | `StochHomog.citedSingularRelaxation` | `RelaxUpper.lean` | **prouvé**, pour $D$ ouvert borné quelconque |
| Remarque A.7 : (R₁) ⇒ $\mathpzc ZL\ge\alpha\vert\xi\vert^p$ | `StochHomog.le_Zenv` (avec `setIntegral_fderiv_eq_zero`) | `Quasiconvex.lean` | **prouvé** |
| Définition A.8 (familles $\mathcal V_\delta(A)$ de cubes disjoints d'adhérence dans $A$, comme dans l'article corrigé), **Théorème A.9** (enveloppe de Vitali, avec l'égalité) | `Homogenization.vitaliEnv`, `StochHomog.theorem_A9` (bibliothèque : `vitaliEnvelope_full`, `vitaliEnvelopeUpper`) | `VitaliA9.lean`, bibliothèque (`Vitali.lean`, `VitaliEquality.lean`) | **prouvé** |
| Définition A.10 (processus sous-additif : les trois conditions sur un même $\Omega_0$ de probabilité 1) | `StochHomog.IsSubadditiveProcess` | `Ergodic.lean` | définition |
| Théorème A.11 (théorème ergodique sous-additif) | `StochHomog.citedSubadditiveErgodic` | `SubadditiveErgodic.lean` | **prouvé** |
| Lemme A.12 (Ben Belgacem ; $\beta$ ne dépend que de $N,p,\gamma,\widetilde\delta$) | `StochHomog.citedBenBelgacem` | `CitedBenBelgacem.lean` | **prouvé** |
| **Lemme A.13** : $L<\infty$ sur $\{\det\neq0\}$ ⇒ $\widehat{\mathpzc Z}L$ et $\mathpzc ZL$ finies | `StochHomog.lemma_A13` (énoncé exact) ; plus fort : `Zaff_ne_top_of_det` ($L<\infty$ sur $\{\vert\det\vert\ge\gamma\}$ suffit) | `DetFinite.lean` | **prouvé** |
| **Proposition A.14** (mesurabilité de $\mathpzc ZW$ pour la tribu complétée) | `StochHomog.prop_A14_measurability` | `ZjMeasurable.lean` | **prouvé** |
| **Corollaire A.15 (a)** ($\mathpzc ZL$ vérifie (M)) | `StochHomog.measurableEnough_Zenv_analytic` | `ZenvMeasurableEnough.lean` | **prouvé** |
| **Corollaire A.15 (b)** (mesurabilité de $\omega\mapsto\int_A\mathpzc ZW\,\mathbb 1_{E(\omega)}$) | `StochHomog.coro_A15b_measurability` (avec `aemeasurable_lintegral_indicator`) | `ZjMeasurable.lean` | **prouvé** |

Ne sont pas formalisés : les Remarques 2.1, 2.3 et 2.12, qui sont des commentaires sur l'article
(« n'est utilisé que dans… », « n'est pas utilisé dans la suite », « le seul effet des perforations
est… ») sans contenu mathématique propre. **Tous les autres énoncés numérotés de l'article
(définitions, lemmes, propositions, théorèmes, corollaires, remarques) sont formalisés.**

Dans `Envelopes/` (`FonsecaA1.lean`, `Dacorogna.lean`), les énoncés portent sur un intégrande
quelconque, sans mesurabilité : l'intégrale `∫⁻` de Lean est alors l'intégrale inférieure. Ces
fichiers sont réutilisables pour d'autres formalisations.

### Mesurabilité de $\mathpzc ZW$ (Proposition A.14, Corollaire A.15)

| Étape | Déclaration Lean | Fichier |
|---|---|---|
| Les ensembles analytiques d'un espace polonais sont négligeables-mesurables pour toute mesure s-finie (Lusin) | `AnalyticSet.nullMeasurableSet'` | `AnalyticNull.lean` |
| Factorisation $W(\omega,x,\xi)=W'(\psi(\omega),x,\xi)$ par l'espace de Cantor ($\psi$, $W'$ mesurables) | `exists_factor_cantor` | `CantorFactor.lean` |
| Paramétrage polonais de $W^{1,\infty}_0(Y)$ (Arzelà–Ascoli) et $\mathpzc ZL=\inf_\theta J(\theta)$ | `lipDecode`, `Zenv_eq_iInf_lipParam` | `LipParam.lean` |
| $(\omega,x)\mapsto\mathpzc ZW(\omega,x,\xi)$ p.p.-mesurable pour $\mathbb P\otimes\mathcal L^N$ (projection d'un borélien) | `aemeasurable_Zenv_section` | `ZenvMeasurable.lean` |
| Carathéodory : passage de $\xi$ fixé à $\xi+g(x)$, par continuité de $\mathpzc ZW$ en $\xi$ | `aemeasurable_comp_of_continuous` | `ZenvMeasurableEnough.lean` |
| **Proposition A.14** | `prop_A14_measurability` | `ZjMeasurable.lean` |
| **Corollaire A.15(a)** (utilisé pour le Théorème 3.8, via la Remarque 3.4) | `measurableEnough_Zenv_analytic` | `ZenvMeasurableEnough.lean` |
| **Corollaire A.15(b)** (utilisé pour le Théorème 3.19) | `coro_A15b_measurability` | `ZjMeasurable.lean` |
| Mesurabilité de $\mathcal S^\xi$ pour $\mathpzc ZW$ (étape 2 de la preuve du Théorème 3.19) | `aemeasurable_Sxi_ae`, `Sxi_Zenv_aemeasurable_of_randomIntegrand` | `ZjMeasurable.lean` |

La complétude de $(\Omega,\mathcal F,\mathbb P)$ n'est pas utilisée.

### Résultats cités démontrés

Comme dans la bibliothèque `Homogenization`, les théorèmes que l'article cite sans les démontrer
sont d'abord des hypothèses explicites et nommées (`CitedRellich`, `CitedMeasureLimit`,
`CitedLpDifferentiability`, `CitedSubadditiveErgodic`, `CitedSingularRelaxation`,
`CitedCellExtension`, `CitedBiLipComposition`, `CitedZLipschitz`, `CitedBenBelgacem`,
`CitedFonsecaRankOne`, `CitedLscQuasiconvex`, `CitedPoincareWirtinger`, `PWCell`) des énoncés
intermédiaires. **Toutes sont démontrées** et branchées dans `Assembly.lean` puis `Final.lean`.

| Résultat cité | Preuve | Fichier | Méthode |
|---|---|---|---|
| Proposition A.1(b) (`CitedFonsecaRankOne`) | `StochHomog.citedFonsecaRankOne` | `CitedFonseca.lean` | (d) sur la cellule pour $\psi\in{\rm Aff}_0(Y)$ (`ZU_le_lintegral_Aff0` : recouvrement de Vitali de chaque pièce affine, recollement de copies $\eta$-optimales lipschitziennes, Rademacher), d'où $\mathpzc Z_{\rm aff}\mathpzc ZL=\mathpzc ZL$ (`Zaff_ZU_eq`), puis convexité rang-un de $\mathpzc Z_{\rm aff}$ (bibliothèque, `Zaff_rankOneConvexOn`) ; aucune mesurabilité de $L$ n'est utilisée |
| Estimation (4.67) (`CitedZLipschitz`) | `StochHomog.citedZLipschitz` ($1\le p<\infty$) | `CitedZLipschitz.lean` | $\mathpzc ZL$ fini ⇒ rang-un convexe (ci-dessus) ⇒ convexe en chaque coordonnée matricielle (bibliothèque) ; [Dacorogna, Prop. 2.32] en coordonnées (`CoordConvexOn.toReal_sub_le_growth`), coordonnée par coordonnée dans le cube de rayon $1+\max(\vert y\vert,\vert y'\vert)$ |
| Lemme A.12 (`CitedBenBelgacem`) | `StochHomog.citedBenBelgacem` ($N\ge1$) | `CitedBenBelgacem.lean` | preuve directe par laminations (différente de celle de Ben Belgacem, par valeurs singulières) : les coefficients diagonaux sont remplacés un à un par $\pm c$, $c=K(1+\vert\xi\vert)$, $K=2N!+2\gamma+1$ ; aux $2^N$ feuilles, $\vert\det\vert\ge c^N-N!\vert\xi\vert c^{N-1}\ge\gamma$ (formule de Leibniz, `abs_det_ge_of_diag`) |
| Compacité faible-* des mesures (`CitedMeasureLimit`) | `Homogenization.citedMeasureLimit_holds` | bibliothèque (`MeasureLimit.lean`) | Prokhorov et portmanteau |
| Différentiabilité $L^p$ [Ziemer, Th. 3.4.2] (`CitedLpDifferentiability`) | `StochHomog.citedLpDifferentiability` ($O$ ouvert, $1\le p<\infty$, $a=u(x_0)$ pour un représentant mesurable) | `LpDiff.lean` | Poincaré–Wirtinger sur les cubes sous forme d'intégrale double, $\int_Q\int_Q\vert v(w)-v(y)\vert^p\le 2^Nr^p\vert Q\vert\int_Q\vert\nabla v\vert^p$ (`pw2_C1` : segments, Jensen, homothéties ; `pw2_weak` : mollification et Fatou) ; en un point de Lebesgue $L^p$ de $u$ et de $\nabla u$, choix d'une valeur $c(s)$ sur chaque cube (`exists_center_pw`) et télescopage dyadique (`enorm_sub_le_of_dyadic`) |
| Composition bi-lipschitzienne dans $W^{1,p}$, (3.10) (`CitedBiLipComposition`) | `StochHomog.citedBiLipComposition` ($1\le p<\infty$) | `BiLip.lean` | inégalité de changement de variables $\Phi_*(\mathcal L^N\lfloor s)\le L^N\mathcal L^N\lfloor\Phi(s)$ (`BiLipOn.map_le`) ; règle de chaîne pour $f$ de classe $C^1$ (Rademacher, extension lipschitzienne, `hasWeakGrad_comp_of_contDiff`) ; cas général par mollification locale et passage à la limite (`tendsto_integral_clm_comp`) |
| Théorème 3.13 (extension, Cioranescu–Saint Jean Paulin) (`CitedCellExtension`) | `StochHomog.citedCellExtension_of_poincareWirtinger` ($1\le p<\infty$) avec `poincareWirtinger_cell` | `Reflection.lean`, `Extension.lean`, `PoincareCell.lean` | réflexion $R(z)=(2g(z')-z_0,z')$ à travers un graphe lipschitzien (`reflect_W1p`, `hasWeakGrad_reflFun`) ; cartes lipschitziennes du trou, partition de l'unité, extension dans chaque carte (`chart_extension`), recollement (`exists_extension_full`) ; borne sur le gradient seul par $Pu=E(u-\bar u)+\bar u$ et Poincaré–Wirtinger. La linéarité de $P_H$ n'est pas utilisée |
| Théorème A.11 [Akcoglu–Krengel] (`CitedSubadditiveErgodic`) | `StochHomog.citedSubadditiveErgodic` (tout $N$) | `Birkhoff.lean`, `ErgodicZN.lean`, `SubadditiveErgodic.lean` | (1) théorème ergodique ponctuel de Birkhoff (lemme maximal de Garsia, `exists_birkhoffLimit` ; absent de Mathlib), version bilatérale uniforme (`ZAct1.exists_limit_uniform`) ; (2) théorème ergodique sur les pavés de $\mathbb Z^N$, uniforme en la position du pavé (`ae_boxSum_uniform`) ; (3) pavage par les cellules $z+]0,k[^N$ moyenné sur les classes de résidus (`SubaddAt.tile`) ⇒ majoration ; inégalité maximale d'Akcoglu–Krengel (`maximal_count`, `measureReal_maxSet_le`) ⇒ minoration (`ae_lower_centred`) ; cube quelconque $\varepsilon^{-1}Q$ (`lower_asymp`) |
| Théorème A.6 [OAH-NC-JPM-2017, Th. 3.8] (`CitedSingularRelaxation`) | `StochHomog.citedSingularRelaxation` ($1\le p<\infty$, $D$ ouvert borné **quelconque**) | `ZenvQc.lean`, `RelaxLower.lean`, `RelaxRecovery.lean`, `RelaxDensity.lean`, `RelaxUpper.lean` | (a) $\mathpzc ZL(x,\cdot)$ continue et quasiconvexe, $\mathpzc ZL$ mesurable ; (P) entraîne que $\lambda$ est continue p.p. (`ae_continuousAt_of_inClassLambda`). (b) Borne inférieure par blow-up (`lintegral_Zenv_le_lscEnv`). (c) Recouvrement (`exists_recovery`) pour $u$ à gradient localement constant p.p. (d) Densité forte de ces fonctions dans $W^{1,p}(D)$ (`exists_locConstGrad_approx`). (e) Conclusion (`lscEnv_le_lintegral_Zenv`). Aucune régularité de $D$ n'est requise |
| Rellich–Kondrachov (`CitedRellich`) | `StochHomog.citedRellich` ($1<p<\infty$, $O$ ouvert borné à bord lipschitzien) | `WeakCompact.lean`, `Rellich.lean`, `RellichDomain.lean` | (a) sur un cube pour $W^{1,p}_0$ (`rellich_W1p0`) ; (b) prolongement $W^{1,p}(O)\to W^{1,p}_0(Q_R)$ (`exists_extension_domain`) ; (c) la limite est dans $W^{1,p}(O)$ (`exists_W1p_of_tendsto`, $p>1$). **Hypothèse $p>1$** (celle de l'article) : avec une limite dans $W^{1,p}$, l'énoncé est faux pour $p=1$ |
| Poincaré–Wirtinger sur les cellules $]0,1[^N\setminus\overline H$ (`PWCell`) | `StochHomog.poincareWirtinger_cell` ($1\le p<\infty$) | `PoincareCell.lean` | par l'absurde et compacité (`exists_poincareWirtinger_of_compact`), prolongement au cube et Rellich sur le cube (`rellich_cube`) ; la limite a un gradient faible nul, donc est constante sur l'ouvert connexe (`ae_eq_const_of_grad_zero`) |
| Poincaré–Wirtinger sur $O$ (`CitedPoincareWirtinger`, Proposition 2.11) | `StochHomog.citedPoincareWirtinger` ($1\le p<\infty$, $O$ ouvert borné connexe à bord lipschitzien) | `PoincareCell.lean` | même argument |
| s.c.i. ⇒ quasiconvexité [Dacorogna] (`CitedLscQuasiconvex`, Proposition 3.17 (b)) | `StochHomog.citedLscQuasiconvex` | `CitedLscQc.lean` | pour $\varphi\in W^{1,\infty}_0(Y)$ : recouvrement de Vitali d'un cube $Q\subset O$, recollement de copies de $\varphi$ (`exists_glue_cells`), $u_\delta\to\xi x$ uniformément ; seule la finitude de $f(\xi)$ est utilisée |

Précisions sur les énoncés cités :

* Lemme A.12 : la constante $\beta$ ne dépend que de $\gamma,\widetilde\delta$ (et $N,p$), pas de
  $L$ ; cette uniformité (vraie dans la preuve de Ben Belgacem) est nécessaire dans la preuve du
  Corollaire 5.1, où $L=W(\omega,x,\cdot)$ ; elle figure désormais dans l'énoncé de l'article.
* L'enveloppe rang-un convexe `Renv` ($\mathpzc R$) et ses lemmes élémentaires sont **copiés**
  (avec attribution) de la formalisation `Passage 3d-2d-det`
  (`det3d2d/Det3D2D/Section3/RankOneEnvelope.lean`), sans modifier ce dossier.
* Lemme de Dacorogna–Ribeiro : non utilisé. L'article le remplace par le Lemme A.13, démontré
  dans `DetFinite.lean` par les pyramides affines par morceaux de la bibliothèque
  (`Zaff_ne_top_of_pyramid`, `lemmaree`).

### Assemblage (`Assembly.lean`)

Les théorèmes principaux avec tous les résultats cités démontrés branchés, sauf Rellich et
Poincaré–Wirtinger (branchés dans `Final.lean`) : `gammaConverges_final` (Th. 3.3),
`secondGammaConverges_final` (Th. 3.8), `stochasticHomogenization_final` (Th. 3.16),
`stochasticHomogenizationSingular_final` (Th. 3.19), leurs variantes `_of_randomIntegrand_final`,
`coroStochasticHomogDet_final` (Cor. 5.1). L'hypothèse de mesurabilité de $\mathpzc ZW_\varepsilon$
(`hZm`) y est éliminée par le Corollaire A.15(a).

### Théorèmes complets (`Final.lean`, `FinalWhom.lean`, `Prop211Full.lean`, `Coro51Full.lean`, `Prop317Full.lean`)

Les hypothèses sont celles de l'article : $1<p<\infty$, $O$ ouvert borné (connexe pour la
Proposition 2.11) à bord lipschitzien, $W$ intégrande aléatoire (`hWj`, note de bas de page du §1).

| Énoncé de l'article | Théorème complet | Hypothèses hors article |
|---|---|---|
| Proposition 2.11 | `prop211_complete` (énoncé complet), `tendsto_thetaE_complete` | aucune |
| Théorème 3.3 | `gammaConverges_complete` | aucune |
| Théorème 3.8 | `secondGammaConverges_complete` | aucune |
| Théorème 3.16 | `stochasticHomogenization_of_randomIntegrand_complete`, `Whom_continuous_complete`, `Whom_ergodic_complete` | aucune |
| Proposition 3.17 | `prop317_complete`, `prop317_b_complete` | aucune |
| Théorème 3.19 | `stochasticHomogenizationSingular_of_randomIntegrand_complete`, `WhomSing_continuous_complete`, `WhomSing_ergodic_complete` | aucune |
| Remarque 3.20 | `remark320_complete`, `remark320_b_complete` | aucune |
| Corollaire 5.1 | `coro_5_1` et `coro_5_1_whom` (énoncé exact) ; `coroStochasticHomogDet_complete` (plus général) | aucune ($\widetilde W$ et $a$ mesurables, pour que $W$ soit un intégrande aléatoire) |

Les variantes avec l'hypothèse `hSm` (mesurabilité du processus $\mathcal S^\xi$, démontrée dans la
note de bas de page de l'étape 2 du Théorème 3.16) sont conservées
(`stochasticHomogenization_complete`, `stochasticHomogenizationSingular_complete`).

### Revue finale : correspondance article ↔ formalisation

* **Tous les énoncés numérotés de l'article**, annexe comprise (résultats cités de la littérature
  inclus), ont un énoncé Lean correspondant (tableaux ci-dessus), sauf les Remarques 2.1, 2.3 et
  2.12 (commentaires sans contenu mathématique) ; tous sont démontrés, avec les seuls axiomes
  `propext`, `Classical.choice`, `Quot.sound`.
* **Hypothèses identiques à celles de l'article** pour la Proposition 2.11, les Théorèmes 3.3, 3.8,
  3.16, 3.19 et le Corollaire 5.1.
* **Écart assumé** : $W_{\rm hom}$ : la formalisation travaille avec la limite $W_{\lim}(\omega,x,\xi)$, qui est
  la version continue de l'article à un ensemble négligeable de $\omega$ près (voir
  « Conventions »).
* **Énoncés inexacts de la version précédente de l'article, corrigés dans l'article et formalisés
  sous forme corrigée** :
  1. Remarque 3.6 (ii) : avec $K_\delta=\overline U\setminus V_\delta$,
     $V_\delta=\{x\in U:{\rm dist}(x,\mathpzc N)<\delta\}$, $\lambda|_{K_\delta}$ n'est pas continue en
     général aux points de $\partial U\cap\mathpzc N$ (exemple : $\lambda=\mathbb 1_{\{x_1>0\}}$, $U$
     boule centrée en $0$), et $\lim_{\delta\to0}\mathcal L^N(V_\delta)=0$ ne donne pas
     $\mathcal L^N(\overline U\setminus K_\delta)<\delta$. Forme démontrée : si
     $\mathcal L^N(\overline{\mathpzc N})=0$ alors $\lambda\in\Lambda$ (`remark36_ii`).
  2. Remarque 4.1 : la conclusion « pour p.t. $x$, $\mu(Q_\rho(x))=\mu^a(Q_\rho(x))$ pour $\rho$
     petit » est fausse en général ($\mu^s=\sum_n2^{-n}\delta_{q_n}$, $q_n$ dense : $\spt\mu^s=\overline O$).
     Seule (4.12) est utilisée, et elle est vraie par le théorème de différentiation de Besicovitch
     (`remark41_density`) ; la formalisation de la Proposition 3.1 n'utilise pas la remarque.
  3. Après l'audit indépendant (voir ci-dessous) : Lemme A.12 (uniformité de $\beta$, nécessaire au
     Corollaire 5.1, ajoutée à l'énoncé) ; Proposition A.1 (c) (le caractère Carathéodory de
     $\mathpzc ZL$ n'est affirmé que sous croissance $p$, seul cas couvert par le Corollaire A.15(a)) ;
     Théorème 3.13 (« linear » retiré : la linéarité n'est pas utilisée ; l'étape 4 du Lemme 3.14
     utilise l'estimation $L^p$ au lieu de la linéarité) ; familles $\mathcal V_\delta(A)$ avec
     $\overline{Q_i}\subset A$ ; Définition 3.5 ($\delta_0$ indépendant de $U$) ; Remarque 3.6 (ii)
     précisée.
  4. Après le second audit : fin de l'étape 2 de la Proposition 3.1. L'égalité d'Alexandrov
     n'étant valable que pour $\rho$ hors d'un ensemble dénombrable $D$, la preuve ne donnait la
     conclusion que pour la limsup sur $\rho\notin D$. La preuve corrigée utilise, pour **tout**
     $\rho$ petit, $\limsup_\varepsilon\mu_\varepsilon(Q_\rho(x_0))\le\mu(\overline Q_\rho(x_0))$
     (4.14) et $f(x_0)=\lim_\rho\mu(\overline Q_\rho(x_0))/\mathcal L^N(Q_\rho(x_0))$ (4.15),
     comme la formalisation.
* **Résultats plus forts que l'article** : relaxation singulière pour $D$ ouvert borné
  quelconque ; Poincaré–Wirtinger et Rellich (sans limite
  $W^{1,p}$) aussi pour $p=1$ ; Lemme A.13 sous l'hypothèse plus faible
  $L<\infty$ sur $\{\vert\det\vert\ge\gamma\}$.

### Audit indépendant

Un audit indépendant (relecture énoncé par énoncé de l'article et des énoncés Lean, recompilation,
vérification des axiomes et des noms cités) a confirmé l'absence de `sorry`/`axiom`, l'existence de
tous les noms cités et la fidélité des théorèmes principaux. Ses remarques ont été traitées :
énoncés Lean ajoutés (`prop211_complete`, `coro_5_1_whom`, `lemma313_explicit`,
`GammaLiminfOe_le_liminf`, `remark39_b`, `isOpen_E`, `prop317_b_complete`,
`remark320_b_complete`), théorèmes `_complete` ajoutés à `scripts/CheckAxioms.lean`, corrections de
l'article (voir « Énoncés inexacts… », point 3) et du présent fichier. Un second audit, ciblé sur
ces ajouts, les a jugés fidèles ; il a relevé une lacune dans la preuve de la Proposition 3.1 de
l'article (point 4), corrigée, et des références de fichiers, mises à jour.

### Conventions et fidélité à l'article

* **Théorèmes 3.16 et 3.19, $W_{\rm hom}$.** L'article énonce les deux propriétés : (1)
  $W_{\rm hom}(\omega,\cdot)$ est continue pour tout $\omega$ ; (2) pour tout $\xi$ et p.t.
  $\omega$, $W_{\rm hom}(\omega,\xi)$ est donnée par la formule de l'espérance conditionnelle
  (définie à un négligeable près dépendant de $\xi$) ; la version continue est construite dans la
  preuve (4.58), en posant $W_{\rm hom}=0$ hors d'un ensemble de probabilité 1. La formalisation
  énonce : pour p.t. $\omega$, la Γ-limite est $\int_O W_{\lim}(\omega,x,\nabla u)\,dx$ avec
  $W_{\lim}(\omega,x,\xi)$ indépendant de $x\in O$ ; pour p.t. $\omega$, $W_{\lim}(\omega,x,\cdot)$
  est continue (`homog_limit_continuous`) ; pour tout $\xi$, pour p.t. $\omega$,
  $W_{\lim}(\omega,x,\xi)=W_{\rm hom}(\omega,\xi)$ (formule, `Whom`). C'est le contenu de la preuve
  de l'article, à la modification sur un négligeable près. Dans le cas ergodique,
  `homog_limit_ergodic` donne l'égalité pour p.t. $\omega$ et **tout** $\xi$, comme l'article.
* Théorème 3.16 : (I₃) est écrite $W(\omega,x,\xi)\le W(\omega,x,\zeta)+L|\xi-\zeta|(1+|\xi|^{p-1}
  +|\zeta|^{p-1})$ pour tous $\xi,\zeta$ (équivalente à l'énoncé avec valeur absolue, $W$ étant
  fini par (I₂)). L'estimation lipschitzienne de $\mathcal S^\xi$ utilise $t^{p-1}\le1+t^p$ au lieu
  de l'inégalité de Hölder et un infimum au lieu de la tolérance $\eta$ ; on obtient un module
  $\Lambda(\xi,\zeta)\to0$ quand $\zeta\to\xi$, seule propriété utilisée. La suite dense de $\MM$
  (`denseSeq`) remplace $\QQ^{mN}$.
* Proposition 3.17 (a), minoration : au lieu de la semi-continuité inférieure faible de la norme,
  on démontre directement, par dualité et régularité intérieure de $\mathcal L^N$, l'inégalité
  $|\xi|^p\mathcal L^N(O)\le\liminf\Vert\nabla\widehat u_\varepsilon\Vert^p_{L^p(O)}$ utilisée. La
  quasiconvexité est d'abord obtenue sur le cube unité (`prop316_quasiconvex`), puis au sens de
  l'annexe (`prop317_b_complete`).
* **Processus sous-additifs.** `IsSubadditiveProcess` demande les trois conditions sur **un même**
  ensemble de probabilité 1, pour tous les ensembles à la fois, comme la Définition A.10 de
  l'article (révisée en ce sens : avec des conditions p.s. *pour chaque* ensemble, l'énoncé du
  Théorème A.11, pour une famille non dénombrable de cubes, serait faux). C'est ce que vérifient
  les deux processus de l'article ($\mathcal S_E$ partout, $\mathcal S^\xi$ sur l'ensemble donné
  par (I₀) et (I₂)).
* Mesurabilité de $W_\varepsilon$ : la Proposition 3.1, la Proposition 3.2 et le Théorème 3.3 sont
  démontrés sous la seule propriété (M) de la Remarque 3.4 (`MeasurableEnough` : $x\mapsto
  W_\varepsilon(x,g(x))$ Lebesgue-mesurable pour tout $g$ borélien, ce qui équivaut à (M) avec
  $\xi+g$), vraie pour les intégrandes boréliens (`measurableEnough_of_measurable`, d'où
  `gammaConverges_of_measurable`) et, par le Corollaire A.15(a), pour $\mathpzc ZW_\varepsilon$.
* $\mathbb{R}^N$ porte la norme sup (convention de `Homogenization`), mais la couche
  $B_\varepsilon=\{x\in O:\mathrm{dist}(x,\partial O)\le\sqrt N\varepsilon\}$ du Lemme 3.11 est
  définie, comme dans l'article, avec la distance **euclidienne** à $\partial O$ (`distBdry`).
* Comme dans l'article, les trous $H(\omega)$ sont des parties de $Y=[0,1[^N$, et le Lemme 3.11
  vaut pour tout $\omega$. Dans le Lemme 3.11(d), l'hypothèse $\mathrm{dist}(U,\partial O)>\sqrt
  N\varepsilon$ est écrite point par point, ce qu'elle implique : l'énoncé Lean est un peu plus
  général.
* $W^{1,p}_0(Q)$ est pris au sens de l'article, avec $w=0$ **presque partout** hors de $Q$
  (`W1p0ae`) ; la localité (2.3) est écrite avec `W1p0ae`.
* La compacité (Théorème 2.7) est énoncée pour une suite $\varepsilon_n$ et une extraction, ce qui
  est le sens de « up to a subsequence ».
* Les Γ-limites sont définies à $\omega$ fixé ; la convergence presque sûre de la Définition 2.9
  s'écrit `∀ᵐ ω ∂P, GammaConvergesOe …`.
* Proposition 2.11 : les valeurs $I_\varepsilon(u)-\int_{O_\varepsilon}f\cdot u$ sont dans
  $[-\infty,+\infty]$ (`EReal`) ; seules sont utilisées les propriétés qui servent dans la preuve :
  $I_\varepsilon(u)$ ne dépend que de $\nabla u$, $(A_2)$ et $(A_3)$. L'hypothèse $(A_4)$ n'est pas
  nécessaire à $\theta_\varepsilon\to\theta$ (si $\theta=+\infty$, la preuve donne
  $\theta_\varepsilon\to+\infty$).
* Proposition 3.1 : les troncatures $\varphi_i$ sont celles de la bibliothèque (`cutoff`), avec
  $\Vert\nabla\varphi_i\Vert_\infty\le K_{\ell,\lambda}/\rho$, $K_{\ell,\lambda}$ indépendant de
  $\rho$ et $\varepsilon$, au lieu de $2\ell/(\rho(1-\lambda))$ ; la moyenne sur les couches est
  remplacée par le choix d'une couche réalisant au plus la moyenne. Pour le passage à la limite
  $\rho\to0$, on utilise, comme l'article corrigé, pour **tout** $\rho$ petit
  $\limsup_\varepsilon\mu_\varepsilon(Q_\rho(x_0))\le\mu(\overline Q_\rho(x_0))$ et
  $\limsup_{\rho\to0}\mu(\overline Q_\rho(x_0))/|Q_\rho|\le f(x_0)$ (`limsup_closure_ratio_le`).
* Proposition 3.2, étape 2 : les compétiteurs sont recollés sur une **troncature finie** de la
  famille de Vitali ; sur les cubes restants le compétiteur vaut $u$, d'énergie aussi petite que
  voulu. On obtient les mêmes estimations (4.26)–(4.31) sans montrer que la somme infinie est dans
  $W^{1,p}(O_\varepsilon)$. L'étape 3 n'utilise que l'inégalité
  $\overline{\mathrm m}^{\omega,*}_u(O)\le\int_O\lim_\rho\overline{\mathrm m}^\omega_u(Q_\rho(x))/|Q_\rho|\,dx$
  du Théorème A.9 (`vitaliEnvelopeUpper`). Étape 4 : la tolérance $\eta$ est remplacée par un
  passage à l'infimum sur les compétiteurs $w$.
* Normes : sur $\mathbb{M}$ on utilise la norme d'opérateur de la bibliothèque ; les normes étant
  équivalentes et les constantes existentielles, (C₃), (C₄), (𝒵C₄), (R₁), (R₂) sont équivalentes à
  celles de l'article. (H₀) : distances de la norme sup (équivalent).
* Lemme 3.15 (C₁) : l'argument de densité final passe par les ouverts (recouvrement de Vitali), les
  ensembles mesurables et les fonctions intégrables (`Integrable.induction`), au lieu de la densité
  des fonctions en escalier. La tribu $\mathcal I$ est définie avec $T_z^{-1}A$ au lieu de $T_zA$
  (même classe).
* Lemme 3.14, étape 3 : au lieu d'une partition de l'unité subordonnée au recouvrement
  $\{O_\varepsilon(\omega)\}\cup\{Y^\varepsilon_z\}$, on utilise des fonctions plateau
  $\theta_z\in C^\infty_c(Y^\varepsilon_z)$ égales à $1$ près des trous (`hasWeakGrad_glue`) : même
  idée, les cellules étant disjointes. $Z_\varepsilon$ est fini car $O$ est borné (`Zeps_finite`).
  Étape 4 : la nullité de $P^\varepsilon_z(w)$ dans les cellules ne rencontrant pas $Q_\rho(x_0)$
  découle des estimations (2.2) (au lieu de la linéarité de $P^\varepsilon_z$).
* Classe $\Lambda$ : la constante $\delta_0>0$ de la propriété (P) est indépendante de $U$, comme dans
  la Définition 3.5 corrigée.
* §5 : les noms Lean `hE7`, `hE8`, `hE9` (et `HypE7`–`HypE9` dans le .tex) désignent les
  hypothèses imprimées (E₅), (E₆), (E₇) de l'article.
* §5 : la mesurabilité de $a$ et de $\widetilde W$, implicite dans l'article (pour que $W$ soit un
  intégrande aléatoire), est supposée ; $\widetilde W$ est à valeurs dans $[0,\infty]$ et finie
  p.s. par (E₆).

## Compilation

Nécessite [elan](https://github.com/leanprover/elan). La version de Lean (`v4.33.0`) et celle de
Mathlib sont fixées par `lean-toolchain` et `lake-manifest.json`.

```sh
lake exe cache get   # télécharge Mathlib précompilé
lake build
lake env lean scripts/CheckAxioms.lean
```
