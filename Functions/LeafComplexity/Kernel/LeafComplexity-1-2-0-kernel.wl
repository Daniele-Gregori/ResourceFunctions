(* ::Package:: *)

(* ::Title:: *)
(*LeafComplexity (1.2.0)*)


(* ::Subtitle:: *)
(*Wolfram Resource Function contributed by Daniele Gregori*)


(* ::Section:: *)
(*Package Header*)


BeginPackage["LeafComplexity`"];


LeafComplexity::usage=
"LeafComplexity[expr] gives the sum of all the numeric indivisible subexpressions in expr;
LeafComplexity[expr, f] apply a function f to each indivisible subexpression in expr and take the total;
LeafComplexity[expr, f, g] apply a function f to each indivisible subexpression in expr and apply to it recursively another unary or binary function g.";


Begin["`Private`"];


(* ::Section:: *)
(*Definition*)


(* ::Subsection::Closed:: *)
(*Custom scaling with sum*)


(* ::Input::Initialization:: *)
ClearAll[plc]

plc[e : _Integer | _Real, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s += f@e
plc[e_Symbol, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[symdefQ,
	If[NumericQ[e], s += f@e, s += f@1],
	s += f[e /. symrls]]
plc[e_DirectedInfinity, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s += f@e
plc[e_, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s += f@1

plc[e_Complex, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[compldecQ,
	If[headsQ,
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, ReIm[e], Heads -> True],
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, ReIm[e], Heads -> False]],
	s += f@e]
plc[e_Rational, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[ratdecQ,
	If[headsQ,
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, NumeratorDenominator[e], Heads -> True],
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, NumeratorDenominator[e], Heads -> False]],
	s += f@e]
plc[e_Association, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[assdecQ,
	If[headsQ,
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, Normal[e], Heads -> True],
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, Normal[e], Heads -> False]],
	If[headsQ,
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> True],
		Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> False]]]

plc[e_, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] /; ! AtomQ[e] := If[headsQ,
	Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> True],
	Scan[plc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> False]]

(*Abs, the default f, is given as a value: the default call gets symbols of one argument*)
ResourceFunction["SpecializeDownValues"][plc, "AdditionalValues" -> {{}, {Abs}}];


(* ::Subsection::Closed:: *)
(*Custom scaling with product*)


(* ::Input::Initialization:: *)
ClearAll[tlc]

tlc[e : _Integer | _Real, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s *= f@e
tlc[e_Symbol, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[symdefQ,
	If[NumericQ[e], s *= f@e, s *= f@1],
	s *= f[e /. symrls]]
tlc[e_DirectedInfinity, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s *= f@e
tlc[e_, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s *= f@1

tlc[e_Complex, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[compldecQ,
	If[headsQ,
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, ReIm[e], Heads -> True],
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, ReIm[e], Heads -> False]],
	s *= f@e]
tlc[e_Rational, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[ratdecQ,
	If[headsQ,
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, NumeratorDenominator[e], Heads -> True],
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, NumeratorDenominator[e], Heads -> False]],
	s *= f@e]
tlc[e_Association, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[assdecQ,
	If[headsQ,
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, Normal[e], Heads -> True],
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, Normal[e], Heads -> False]],
	If[headsQ,
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> True],
		Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> False]]]

tlc[e_, f_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] /; ! AtomQ[e] := If[headsQ,
	Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> True],
	Scan[tlc[#, f, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> False]]

(*Abs is given as a value here too: a product of the absolute values gets symbols of one argument*)
ResourceFunction["SpecializeDownValues"][tlc, "AdditionalValues" -> {{}, {Abs}}];


(* ::Subsection::Closed:: *)
(*Custom wrapping*)


(* ::Input::Initialization:: *)
ClearAll[wlc]

wlc[e : _Integer | _Real, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s = g[s, f@e]
wlc[e_Symbol, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[symdefQ,
	If[NumericQ[e], s = g[s, f@e], s = g[s, f@1]],
	s = g[s, f[e /. symrls]]]
wlc[e_DirectedInfinity, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s = g[s, f@e]
wlc[e_, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := s = g[s, f@1]

wlc[e_Complex, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[compldecQ,
	If[headsQ,
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, ReIm[e], Heads -> True],
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, ReIm[e], Heads -> False]],
	s = g[s, f@e]]
wlc[e_Rational, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[ratdecQ,
	If[headsQ,
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, NumeratorDenominator[e], Heads -> True],
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, NumeratorDenominator[e], Heads -> False]],
	s = g[s, f@e]]
wlc[e_Association, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] := If[assdecQ,
	If[headsQ,
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, Normal[e], Heads -> True],
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, Normal[e], Heads -> False]],
	If[headsQ,
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> True],
		Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> False]]]

wlc[e_, f_, g_, headsQ_, symdefQ_, compldecQ_, ratdecQ_, assdecQ_] /; ! AtomQ[e] := If[headsQ,
	Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> True],
	Scan[wlc[#, f, g, headsQ, symdefQ, compldecQ, ratdecQ, assdecQ] &, e, Heads -> False]]

ResourceFunction["SpecializeDownValues"][wlc];


(* ::Subsection::Closed:: *)
(*Choice of the kernel*)


(* ::Input::Initialization:: *)
ClearAll[lc]

lc[e_, f_, Plus, flags__] := plc[e, f, flags]
lc[e_, f_, Times, flags__] := tlc[e, f, flags]
lc[e_, f_, g_, flags__] := wlc[e, f, g, flags]


(* ::Subsection::Closed:: *)
(*Main*)


(* ::Input::Initialization:: *)
ClearAll[LeafComplexity, leafComplexity]

defsymrls = {e_?NumericQ :> e, _Symbol -> 1};

Options[LeafComplexity] = {Heads -> True, "SymbolWeights" -> defsymrls, "DecomposedHeads" -> {Rational, Complex}};

(*shortcut: with the default values of the options the flags are known*)
With[{defvals = {Heads, "SymbolWeights", "DecomposedHeads"} /. Options[LeafComplexity]},
	leafComplexity[expr_, f_, g_, Verbatim[defvals]] :=
		Block[{s = 1}, lc[expr, f, g, True, True, True, True, False]; s]]

(*one definition for the three usages: the options are read once and the flags are computed in the call*)
leafComplexity[expr_, f_, g_, {headsQ_, symwgts_, dechds_}] :=
	Block[{s = 1(*see important definition detail*), symrls = symwgts, dec = Flatten@List@dechds},
	lc[expr, f, g, headsQ, symrls === defsymrls, MemberQ[dec, Complex], MemberQ[dec, Rational], MemberQ[dec, Association]]; s]

LeafComplexity[expr_, opt : OptionsPattern[LeafComplexity]] :=
	leafComplexity[expr, Abs, Plus, OptionValue[{Heads, "SymbolWeights", "DecomposedHeads"}]]

LeafComplexity[expr_, f : _Function | _Symbol, opt : OptionsPattern[LeafComplexity]] :=
	leafComplexity[expr, f, Plus, OptionValue[{Heads, "SymbolWeights", "DecomposedHeads"}]]

LeafComplexity[expr_, f : _Function | _Symbol, g : _Function | _Symbol, opt : OptionsPattern[LeafComplexity]] :=
	leafComplexity[expr, f, g, OptionValue[{Heads, "SymbolWeights", "DecomposedHeads"}]]


(* ::Section:: *)
(*Package Footer*)


End[];
EndPackage[];
