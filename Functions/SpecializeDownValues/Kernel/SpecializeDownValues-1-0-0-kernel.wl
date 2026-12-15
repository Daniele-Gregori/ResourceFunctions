(* ::Package:: *)

(* ::Title:: *)
(*SpecializeDownValues (1.0.0)*)


(* ::Subtitle:: *)
(*Wolfram Resource Function contributed by Daniele Gregori*)


(* ::Section:: *)
(*Definition*)


(* ::Subsection::Closed:: *)
(*Context*)


(* ::Text:: *)
(*The internal functions and helpers get a separate context, so that no name of the definition code can be a name of the function that is specialized.*)


(*OWN CONTEXT: NO NAME CLASH WITH THE SPECIALIZED FUNCTION*)
(*BeginPackage: only System` in view while the code is read; with Begin alone the file's context is still seen*)
BeginPackage["`SpecializeDownValues`"];
Begin["`Private`"];


ClearAll[iSpecializeDownValues,validOptionsQ]


(* ::Subsection::Closed:: *)
(*Helpers*)


(* ::Subsubsection::Closed:: *)
(*Options*)


(* ::Item::Closed:: *)
(*Option symbols*)


(* ::ItemParagraph:: *)
(*Clear symbols for options, set later internally by Block:*)


(*OPTION SYMBOLS, NO VALUE HERE: SET BY Block PER CALL, READ BY THE DEFINITIONS BELOW*)
(*so the definitions that read them are made once, outside iSpecializeDownValues, and still follow each call*)
ClearAll[additionalValues,evaluatedFunctions,memoizeSetting]


(* ::Item::Closed:: *)
(*Option check*)


(* ::ItemParagraph:: *)
(*Option validator, to be applied to the final main function so that with bad options the latter stays unevaluated:*)


(*GUARD: OPTIONS VALID? ELSE THE CALL STAYS UNEVALUATED*)
validOptionsQ[givenRules_,knownOptions_,givenAdditionalValues_,givenEvaluatedFunctions_,givenSeparator_,givenMemoizeSetting_]:=
	(*no unknown option*)
	Complement[First/@Flatten[givenRules],First/@knownOptions]==={}&&
	(*"AdditionalValues": list of lists, no patterns*)
	MatchQ[givenAdditionalValues,{___List}]&&
	FreeQ[givenAdditionalValues,_Pattern|_Blank|_BlankSequence|_BlankNullSequence|_Alternatives|_PatternTest|_Condition|
		_Repeated|_RepeatedNull|_Except|_Optional|_PatternSequence|_Verbatim|_HoldPattern]&&
	(*"EvaluatedFunctions": list of symbols*)
	MatchQ[givenEvaluatedFunctions,{___Symbol}]&&
	(*"NameSeparator": Automatic, or letters, digits, $, also ""; rarer name characters (degree sign) refused*)
	MatchQ[givenSeparator,Automatic|_String?(StringMatchQ[#,(LetterCharacter|DigitCharacter|"$")...]&)]&&
	(*"Memoize": four settings*)
	MatchQ[givenMemoizeSetting,None|All|"Inferred"|"Additional"]


(* ::Item::Closed:: *)
(*Memoize applicability*)


(* ::ItemParagraph:: *)
(*Helper to determine the applicability of the "Memoize" option value:*)


(*"Memoize": KEEP THE VALUE FOR THESE ARGUMENT VALUES?*)
(*None answered first, before any lookup. All: any values; "Additional": one of them from "AdditionalValues";
"Inferred": none*)
ClearAll[memoizeAppliesQ]
memoizeAppliesQ[argumentPlaces_,argumentValues_]:=
	If[memoizeSetting===None,False,
		With[{
			(*a value among those of "AdditionalValues" for its argument*)
			hasAdditionalValue=Or@@MapThread[
				#1<=Length[additionalValues]&&MemberQ[additionalValues[[#1]],#2]&,
				{argumentPlaces,argumentValues}]},
			memoizeSetting===All||
			(memoizeSetting==="Additional"&&hasAdditionalValue)||
			(memoizeSetting==="Inferred"&&!hasAdditionalValue)]];


(* ::Subsubsection::Closed:: *)
(*New symbols*)


(* ::Item::Closed:: *)
(*Initial set*)


(*NEW SYMBOL = FUNCTION NAME + SEPARATOR + ENDING: f$$$TF, f$$$2, f$$$T$2$$fast*)


(* ::ItemParagraph:: *)
(*An association of the new symbols written so far, empty at the first reading:*)


(*MEMORY ACROSS CALLS, f$$$T -> f: TELLS OUR SYMBOLS AND REDIRECT RULES FROM THE USER'S, WHATEVER THE SEPARATOR*)
(*kept when this code is read again*)
If[!AssociationQ[allNewSymbols],allNewSymbols=<||>];


(* ::Item::Closed:: *)
(*Redirect parameters*)


(* ::ItemParagraph:: *)
(*Possible arguments of the functions named by the new symbols, as formal symbols which can never be set:*)


(*VALUELESS ARGUMENT NAMES FOR THE REDIRECT RULES: f[\[FormalA]_, True] :> f$$$T[\[FormalA]]*)
(*139: formal letters, script, Greek, and the 10 capital Greek that do not look Latin, listed one by one*)
formalSymbols=Symbol/@Join[
	CharacterRange["\[FormalA]","\[FormalCapitalZ]"],
	CharacterRange["\[FormalScriptA]","\[FormalScriptCapitalZ]"],
	CharacterRange["\[FormalAlpha]","\[FormalOmega]"],
	{"\[FormalCapitalGamma]","\[FormalCapitalDelta]","\[FormalCapitalTheta]","\[FormalCapitalLambda]","\[FormalCapitalXi]",
	"\[FormalCapitalPi]","\[FormalCapitalSigma]","\[FormalCapitalPhi]","\[FormalCapitalPsi]","\[FormalCapitalOmega]"}];


(* ::Item::Closed:: *)
(*New symbol endings*)


(* ::ItemParagraph:: *)
(*The original function parameter values are encoded in the ending of the new symbols:*)


(*otherValues: A FLAG'S VALUES OUTSIDE ITS CASES, "o" IN A NAME. NEVER A VALUE*)
(*one more case of a flag with values, see definitionGroups*)
ClearAll[otherValues]

(*FLAG VALUES -> ENDING, ONE TO ONE: {True, False} -> "TF", {True, 2, "fast"} -> "T$2$$fast"*)
(*T, F written together; with another value among them, all joined by $*)
ClearAll[nameEnding]
nameEnding[flagValues_]:=
	StringReplace[
		StringRiffle[
			(*each value as a string*)
			Replace[flagValues,{
				otherValues->"o",True->"T",False->"F",
				(*string: after its own $*)
				flagValue_String:>"$"<>flagValue,
				(*rational: 1d2 for 1/2*)
				flagValue_Rational:>StringRiffle[ToString/@NumeratorDenominator[flagValue],"d"],
				(*symbol: its name*)
				flagValue_Symbol:>SymbolName[flagValue],
				(*real, as InputForm: p point, e exponent, b backtick of a precision: 0p5, 2p5e10, 0p5b30p*)
				flagValue_Real:>StringReplace[ToString[flagValue,InputForm],{"."->"p","*^"->"e","`"->"b"}],
				(*integer: its digits*)
				flagValue_:>ToString[flagValue]},{1}],
			(*joined: by nothing when all are True or False, else by $*)
			If[MatchQ[flagValues,{(True|False)...}],"","$"]],
		(*minus sign: m*)
		"-"->"m"];


(* ::Item::Closed:: *)
(*Nameable values*)


(* ::ItemParagraph:: *)
(*Pattern for the values that can be written in a new symbol:*)


(*NAMEABLE VALUES. A CASE THAT IS NOT: NO NEW SYMBOLS FOR ITS GROUP*)
(*string: any of letters and digits, it has its own $; symbol: letters only, not T, F, TF, ... nor o*)
nameableValuePattern=True|False|_Integer|_Rational|_Real|
	_String?(StringMatchQ[#,(LetterCharacter|DigitCharacter)..]&)|
	_Symbol?(StringMatchQ[SymbolName[#],LetterCharacter..]&&!StringMatchQ[SymbolName[#],("T"|"F")..|"o"]&);


(* ::Subsubsection::Closed:: *)
(*Left-hand sides*)


(* ::Item::Closed:: *)
(*Call and arity*)


(*HELD LEFT-HAND SIDES, Hold[f[x_, p_]], Hold[f[x_, p_] /; cond]: CALL POSITION, PLAIN?, PATTERN NAMES OFF*)


(* ::ItemParagraph:: *)
(*Position of the function call and its number of arguments:*)


(*CALL POSITION: {1}, OR {1, 1} UNDER A CONDITION. NUMBER OF ARGUMENTS*)
ClearAll[callPosition,countArguments]
callPosition[heldLeftSide_]:=If[MatchQ[heldLeftSide,Hold[_Condition]],{1,1},{1}];
countArguments[heldLeftSide_]:=
	Extract[heldLeftSide,callPosition[heldLeftSide],Function[functionCall,Length[Unevaluated[functionCall]],HoldAll]];


(* ::Item::Closed:: *)
(*Plain LHS*)


(* ::ItemParagraph:: *)
(*Left-hand side without pattern and condition:*)


(*PLAIN: NO PATTERN, NO CONDITION, f[True, 2]. A CALL IS A LOOKUP*)
ClearAll[plainLeftSideQ]
plainLeftSideQ[anyLeftSide_]:=FreeQ[anyLeftSide,_Pattern|_Blank|_BlankSequence|_BlankNullSequence|_Condition];


(* ::Item::Closed:: *)
(*Unnamed patterns*)


(* ::ItemParagraph:: *)
(*Remove pattern label to avoid spurious mismatches:*)


(*f[x_, True] SAME AS f[y_, True]: COMPARED WITHOUT PATTERN NAMES*)
ClearAll[withoutPatternNames]
withoutPatternNames[heldLeftSide_]:=heldLeftSide//.Verbatim[Pattern][_,pattern_]:>pattern;


(* ::Subsubsection::Closed:: *)
(*Values*)


(* ::Item::Closed:: *)
(*Constant symbols*)


(*DECIDED NOW OR LEFT TO THE CALL: A TEST IS DECIDED ONLY IF ALL IN IT ARE VALUES*)


(* ::ItemParagraph:: *)
(*Patterns for system symbols that are invariant under evaluation:*)


(*SELF-EVALUATING SYSTEM SYMBOL (Automatic, None, All): CAN BE A CASE*)
(*True, False excluded: values of their own*)
constantSymbolPattern=Except[True|False,_Symbol]?
	(Function[candidateSymbol,Context[candidateSymbol]==="System`"&&candidateSymbol===Unevaluated[candidateSymbol],HoldAll]);


(* ::Item::Closed:: *)
(*Literals and values*)


(* ::ItemParagraph:: *)
(*Pattern for what counts as value (that is, what a flag is compared with, and what the logic rules decide on):*)


(*LITERAL: NUMBER, STRING, CONSTANT SYMBOL, OR FROM "AdditionalValues"*)
(*a held rational is Times[n, Power[d, -1]]; True, False of the option are no literals; := because made from
additionalValues: the second Block makes it once per call, with the four made from it*)
literalPattern:=_Integer|_Rational|_Real|_String|
	Verbatim[Times][_Integer,Verbatim[Power][Except[0,_Integer],-1]]|
	constantSymbolPattern|
	Alternatives@@(Verbatim/@DeleteCases[Join@@additionalValues,True|False]);

(*VALUE: True, False OR LITERAL. logicRules DECIDES ONLY ON VALUES*)
valuePattern:=True|False|literalPattern;


(* ::Item::Closed:: *)
(*Blanks and forms*)


(* ::ItemParagraph:: *)
(*Blank pattern:*)


(*_ AND _h: x_ OR x_h CAN BE A FLAG*)
(*h: a symbol without a value of its own*)
blankPattern=Verbatim[_]|Verbatim[Blank][_Symbol?(Function[head,OwnValues[head]==={},HoldAll])];


(* ::ItemParagraph:: *)
(*Patterns for Switch and MatchQ:*)


(*Switch FORM MATCHABLE NOW: VALUE, _, _h*)
formPattern:=valuePattern|blankPattern;

(*Hold[VALUE, FORM] MATCHABLE NOW: GUARD OF THE Switch, MatchQ RULES*)
(*form or alternatives of forms; Hold @@ {...}: Hold[valuePattern, ...] would keep the names, not their patterns*)
valueAndFormPattern:=Hold@@{
						valuePattern,
						formPattern|Verbatim[Alternatives][formPattern..]};


(* ::Item::Closed:: *)
(*Held data*)


(* ::ItemParagraph:: *)
(*Pattern for held or unevaluated data:*)


(*INSIDE Hold AND THE LIKE: DATA. VALUES GO IN; NOTHING READ, DECIDED, REDIRECTED*)
heldDataPattern=_Hold|_HoldComplete|_HoldForm|_HoldPattern|_Unevaluated;


(* ::ItemParagraph:: *)
(*Inert holding wrapper:*)


SetAttributes[codeHolder,HoldAllComplete];


(* ::Subsubsection::Closed:: *)
(*Code*)


(* ::Item::Closed:: *)
(*Inert code*)


(* ::ItemParagraph:: *)
(*Helper to determine code which gives the same result whenever evaluated:*)


(*INERT: SAME RESULT WHENEVER EVALUATED, VALUE CAN BE STORED*)
ClearAll[inertCodeQ]
SetAttributes[inertCodeQ,HoldAll];
inertCodeQ[code_]:=
	(*every symbol, heads too:*)
	And@@Cases[Unevaluated[code],codeSymbol_Symbol:>If[Context[codeSymbol]==="System`",
		(*system symbol: numeric function (Plus, Sin), constant (Pi), or one of these four*)
		MemberQ[Attributes[codeSymbol],NumericFunction|Constant]||MemberQ[{List,True,False,Null},Unevaluated[codeSymbol]],
		(*other symbol: no value, no definitions*)
		OwnValues[codeSymbol]==={}&&DownValues[codeSymbol]==={}&&SubValues[codeSymbol]==={}&&UpValues[codeSymbol]==={}],
		{0,Infinity},Heads->True];


(* ::Item::Closed:: *)
(*Code replacement*)


(* ::ItemParagraph:: *)
(*This is a main helper function to rewrite and simplify code, making the tests explicit:*)


(*RULES OUTSIDE HELD DATA: A FIRST RULE RETURNS THE DATA, ReplaceAll GOES NO DEEPER*)
(*replaceFunction: ReplaceAll or ReplaceRepeated; code in codeHolder meanwhile: its own Hold would count as data*)
ClearAll[replaceOutsideHeldData]
replaceOutsideHeldData[replaceFunction_,code_,rules_]:=
	Hold@@replaceFunction[
				codeHolder@@code,
				Prepend[rules,heldData:heldDataPattern:>heldData]];


(* ::Subsection:: *)
(*Specialization*)


(* ::Subsubsection::Closed:: *)
(*Flags*)


(* ::Item:: *)
(*Tests of the code*)


(*CODE READ, NOT RUN: TESTS GIVE FLAGS AND CASES*)


(* ::ItemParagraph:: *)
(*The tests of all code constructs (such as If, Which, Switch, etc.) for which an inference (setting flags and cases) can be made:*)


(*TESTS OF If, Which, Switch, SPLIT AT !, &&, ||, UNEVALUATED: Hold[test], OR Hold[x] -> value FOR x == 2*)
(*MemberQ, MatchQ with values: one comparison per value. Values only found here; logicRules decides*)
ClearAll[testsOfCode]
testsOfCode[heldCode_]:=
	Join[
		(*If: its condition*)
		Extract[heldCode,Append[#,1]&/@Position[heldCode,_If],Hold],
		(*Which: its tests, the odd arguments*)
		Cases[heldCode,HoldPattern[Which[clauses___]]:>Sequence@@(Hold/@Hold[clauses])[[1;;-1;;2]],Infinity],
		(*Switch with True or False among its forms (odd places): its first argument*)
		Cases[heldCode,
			HoldPattern[Switch[switchArgument_,formsAndCodes___]]/;
				MemberQ[Hold[formsAndCodes][[1;;-1;;2]],True|False|Verbatim[Alternatives][___,True|False,___]]:>
				Hold[switchArgument],
			Infinity],
		(*Switch: MatchQ[switchArgument, switchForm] for each form*)
		Cases[heldCode,
			HoldPattern[Switch[switchArgument_,formsAndCodes___]]:>
				Sequence@@Cases[Hold[formsAndCodes][[1;;-1;;2]],switchForm_:>Hold[MatchQ[switchArgument,switchForm]]],
			Infinity]]//.
		{(*!test: test*)
		Hold[!test_]:>Hold[test],
		(*&&, ||: their parts*)
		Hold[(And|Or)[testParts___]]:>Sequence@@(Hold/@Hold[testParts]),
		(*MemberQ[{v1, v2, ...}, c]: c === v1, c === v2, ...*)
		Hold[MemberQ[{listElements___},testedExpression_]]:>
			Sequence@@Cases[Hold[listElements],literalValue:literalPattern:>Hold[testedExpression===literalValue]],
		(*MatchQ[c, v1 | v2 | ...]: the same*)
		Hold[MatchQ[testedExpression_,matchForm_]]:>
			Sequence@@Cases[Replace[Hold[matchForm],Verbatim[Alternatives][alternatives___]:>alternatives,{1}],
				literalValue:literalPattern:>Hold[testedExpression===literalValue]]}/.
		(*symbol compared with a value, either side: Hold[symbol] -> value. Left as Hold[...]: Hold[p], Hold[x > 0]*)
		Verbatim[Hold][(Equal|SameQ|Unequal|UnsameQ)[OrderlessPatternSequence[comparedSymbol_Symbol,literalValue:literalPattern]]]:>
			(Hold[comparedSymbol]->literalValue);


(* ::Item:: *)
(*Cases of an argument*)


(* ::ItemParagraph:: *)
(*The values of the tests to be used for inference:*)


(*CASES: True, False IF TESTED AS IT IS; COMPARED VALUES; "AdditionalValues". ONLY THOSE THE PATTERN MATCHES*)
(*position of the pattern: {1, 2} for k_ in Hold[f[x_, k_]], {1, 1, 2} under a condition*)
ClearAll[casesOfArgument]
casesOfArgument[heldLeftSide_,tests_,position_]:=
	With[{
		(*argument name, held: Hold[x]*)
		heldArgumentName=Extract[heldLeftSide,Append[position,1],Hold],
		(*its pattern: x_ or x_h*)
		argumentPattern=Extract[heldLeftSide,position],
		(*argument of the call itself, not nested in another*)
		isCallArgument=Most[position]===callPosition[heldLeftSide]},
		Select[
			SortBy[
				Union[
					(*True, False: tested as it is, If[p, ...], p && ..., !p, Switch on p with True*)
					If[MemberQ[tests,heldArgumentName],{True,False},{}],
					(*compared values: k == 2, m === "fast", a Switch form, a MemberQ value*)
					Cases[tests,(heldArgumentName->comparedValue_):>comparedValue],
					(*"AdditionalValues" at its place; Last[position] is the argument number only for a call argument*)
					If[isCallArgument&&Last[position]<=Length[additionalValues],additionalValues[[Last[position]]],{}]],
				(*sorted: True, False, the rest in order*)
				{#=!=True&,#=!=False&}],
			(*kept: values the pattern matches; "a" is no case of k_Integer*)
			MatchQ[#,argumentPattern]&]];


(* ::Item:: *)
(*Flags of a definition*)


(* ::ItemParagraph:: *)
(*Key value pairs associating position of the argument in the definition (left-hand side) and cases:*)


(*FLAGS: ARGUMENTS x_, x_h WITH A CASE, AS position -> cases*)
ClearAll[flagsOfDefinition]
flagsOfDefinition[heldLeftSide_,heldCode_]:=
	(*tests of the code, held data left out*)
	With[{tests=testsOfCode[DeleteCases[heldCode,heldDataPattern,{1,Infinity}]]},
		(*each x_ or x_h: position -> cases; no case, no flag*)
		DeleteCases[
			(#->casesOfArgument[heldLeftSide,tests,#])&/@Position[heldLeftSide,Verbatim[Pattern][_,blankPattern]],
			_->{}]];


(* ::Subsubsection::Closed:: *)
(*Logic*)


(* ::Item:: *)
(*Logic rules*)


(*VALUES FOR FLAGS: TESTS DECIDED, DEAD CODE GONE*)


(* ::ItemParagraph:: *)
(*Logical rules to decide values of tests, also dropping redundant code (which a decided test can no longer reach):*)


(*STANDS FOR A MESSAGE: WHAT Check GIVES IN logicRules*)
ClearAll[evaluationFailed]

(*DECIDING RULES, EXACT: THE UNDECIDED STAYS AS WRITTEN, IN ORDER; A Switch MATCHING NO FORM STAYS WHOLE*)
(*Verbatim[And], Verbatim[Or]: Flat, And[a_] would match any And. := because made from the options, once per call*)
logicRules:={
	(*If on True: first branch; on False: second, or Null*)
	HoldPattern[If[True,thenCode_,elseCode_:Null]]:>thenCode,
	HoldPattern[If[False,thenCode_,elseCode_:Null]]:>elseCode,
	(*Which: a False clause dropped*)
	HoldPattern[Which[clausesBefore:PatternSequence[_,_]...,False,_,clausesAfter___]]:>Which[clausesBefore,clausesAfter],
	(*Which: first test True, its code*)
	HoldPattern[Which[True,firstCode_,___]]:>firstCode,
	(*Which: clauses after a True dropped*)
	HoldPattern[Which[clausesBefore:PatternSequence[_,_]..,True,trueClauseCode_,__]]:>Which[clausesBefore,True,trueClauseCode],
	(*Which[]: Null*)
	HoldPattern[Which[]]:>Null,
	(*Switch on a value: first form matches, its code*)
	HoldPattern[Switch[testedValue_,firstForm_,firstCode_,___]]/;
		MatchQ[Hold[testedValue,firstForm],valueAndFormPattern]&&MatchQ[testedValue,firstForm]:>
		firstCode,
	(*Switch on a value: first form dropped if it fails and a later form matches*)
	HoldPattern[Switch[testedValue_,firstForm_,_,laterClauses__]]/;
		MatchQ[Hold[testedValue,firstForm],valueAndFormPattern]&&!MatchQ[testedValue,firstForm]&&
		MemberQ[Hold[laterClauses][[1;;-1;;2]],
			laterForm_/;MatchQ[Hold[testedValue,laterForm],valueAndFormPattern]&&MatchQ[testedValue,laterForm]]:>
		Switch[testedValue,laterClauses],
	(*comparison or evaluated function, on values or on evaluated functions of values: evaluated; kept if a value,
	without message. Sqrt[7] stays, Sqrt[7] > 2 is True*)
	evaluableCall:(Equal|SameQ|Unequal|UnsameQ|Less|Greater|LessEqual|GreaterEqual|Inequality|Alternatives@@evaluatedFunctions)[
		(valuePattern|(Alternatives@@evaluatedFunctions)[valuePattern..])..]:>
		With[{result=Quiet[Check[evaluableCall,evaluationFailed]]},result/;MatchQ[result,valuePattern]],
	(*MemberQ, value in values: evaluated*)
	HoldPattern[MemberQ[{listElements___},testedValue_]]/;MatchQ[Hold[listElements,testedValue],Verbatim[Hold][valuePattern..]]:>
		With[{result=MemberQ[{listElements},testedValue]},result/;True],
	(*MatchQ, value with value, _, _h or alternatives: evaluated*)
	HoldPattern[MatchQ[testedValue_,matchForm_]]/;MatchQ[Hold[testedValue,matchForm],valueAndFormPattern]:>
		With[{result=MatchQ[testedValue,matchForm]},result/;True],
	(*!True, !False*)
	HoldPattern[!True]:>False,
	HoldPattern[!False]:>True,
	(*And: True dropped; what follows a False dropped, the tests before it stay; one test: itself; none: True*)
	Verbatim[And][testsBefore___,True,testsAfter___]:>And[testsBefore,testsAfter],
	Verbatim[And][testsBefore___,False,__]:>And[testsBefore,False],
	Verbatim[And][onlyTest_]:>onlyTest,
	Verbatim[And][]:>True,
	(*Or: likewise*)
	Verbatim[Or][testsBefore___,False,testsAfter___]:>Or[testsBefore,testsAfter],
	Verbatim[Or][testsBefore___,True,__]:>Or[testsBefore,True],
	Verbatim[Or][onlyTest_]:>onlyTest,
	Verbatim[Or][]:>False};


(* ::Item:: *)
(*Specialized definition*)


(* ::ItemParagraph:: *)
(*Auxiliary function to specialize a definition:*)


(*VALUES FOR FLAGS, THEN logicRules TO THE END: f[x_, p_] := If[p, a, b], True -> f[x_, True] := a*)
ClearAll[specializedDefinition]
specializedDefinition[heldLeftSide_,heldCode_,flagPositions_,flagValues_]:=
	(*flag name -> value*)
	With[{nameToValueRules=Thread[(HoldPattern@@@Extract[heldLeftSide,Append[#,1]&/@flagPositions,Hold])->flagValues]},
		{(*left side: values at the flag places, and for their names in a condition*)
		ReplacePart[heldLeftSide,Thread[flagPositions->flagValues]]/.nameToValueRules,
		(*code: values for names, logicRules until nothing changes, outside held data*)
		replaceOutsideHeldData[ReplaceRepeated,heldCode/.nameToValueRules,logicRules]}];


(* ::Subsubsection::Closed:: *)
(*Writing*)


(* ::Item:: *)
(*Definition writing*)


(*CHEAPEST RIGHT FORM, WITHOUT CHANGING WHICH DEFINITION TAKES A CALL*)


(* ::ItemParagraph:: *)
(*Auxiliary functions to write or rewrite definitions:*)


(*THREE WRITERS, EACH FALLS BACK ON THE NEXT:
 - writeStored: VALUE NOW, lhs = rhs; PLAIN AND INERT
 - writeMemoized: VALUE AT FIRST CALL, lhs := lhs = rhs; PLAIN
 - writeDelayed: CODE, lhs := rhs
removeDefinition: lhs =.*)
(*the general definition of each comes last by itself; the first two of writeStored have the same pattern, which keeps
them in the order written*)
ClearAll[writeDelayed,writeMemoized,writeStored,removeDefinition]
writeDelayed[{Hold[leftSide_],Hold[rightSide_]}]:=(leftSide:=rightSide);
writeMemoized[{Hold[leftSide_],Hold[rightSide_]}]/;plainLeftSideQ[Hold[leftSide]]:=(leftSide:=leftSide=rightSide);
writeMemoized[definition_]:=writeDelayed[definition];
(*plain and inert: the value*)
writeStored[{Hold[leftSide:_[arguments___]],Hold[rightSide_]}]/;plainLeftSideQ[Hold[leftSide]]&&inertCodeQ[rightSide]:=
	(leftSide=rightSide);
(*plain and "Memoize" takes its arguments: memoized*)
writeStored[{Hold[leftSide:_[arguments___]],Hold[rightSide_]}]/;
	plainLeftSideQ[Hold[leftSide]]&&memoizeAppliesQ[Range[Length[{arguments}]],{arguments}]:=
	writeMemoized[{Hold[leftSide],Hold[rightSide]}];
(*else: the code*)
writeStored[definition_]:=writeDelayed[definition];
removeDefinition[Hold[leftSide_]]:=(leftSide=.);


(* ::Item:: *)
(*Ordering downvalues*)


(* ::ItemParagraph:: *)
(*Rearrange downvalues in the order in which the kernel should read them:*)


(*FUNCTION'S ORDER KEPT: DOWNVALUES ASSIGNED AS ONE LIST. PLAIN LEFT SIDE, TRIED FIRST BY THE KERNEL: /; True IF AN
EARLIER ONE TAKES ITS CALL*)
(*one by one with := they would be in the kernel's order, kn[e_Integer] before kn[e_]. keepsValue: "Memoize" applies*)
ClearAll[orderedDownValues]
orderedDownValues[keepsValue_,definitionList_]:=
	If[NoneTrue[definitionList[[All,1]],plainLeftSideQ],
		(*no plain left side, the usual: downvalues as they are*)
		Replace[definitionList,{Hold[leftSide_],Hold[rightSide_]}:>(HoldPattern[leftSide]:>rightSide),{1}],
		(*else each definition against those before it*)
		MapIndexed[
			Function[{definition,index},
				Replace[definition,{Hold[leftSide_],Hold[rightSide_]}:>
					Replace[
						{(*left side: a plain one gets /; True if an earlier definition, conditions and tests off,
						matches it*)
						(*/; True: SAME CALLS TAKEN, BUT TRIED IN ITS PLACE*)
						(*{t[x_] :> "first", t[5] :> "second"}: t[5] gives "second", by lookup;
						with t[5] /; True it gives "first", the list's order*)
						If[plainLeftSideQ[Hold[leftSide]]&&AnyTrue[Take[definitionList,First[index]-1],
								MatchQ[Hold[leftSide],
									First[#]//.{Verbatim[Condition][pattern_,_]:>pattern,Verbatim[PatternTest][pattern_,_]:>pattern}]&],
							Hold[leftSide/;True],Hold[leftSide]],
						(*code; plain and memoized: the code that sets it*)
						If[keepsValue&&plainLeftSideQ[Hold[leftSide]],Hold[leftSide=rightSide],Hold[rightSide]]},
						(*as a downvalue*)
						{Hold[finalLeftSide_],Hold[finalRightSide_]}:>(HoldPattern[finalLeftSide]:>finalRightSide)]]],
			definitionList]];


(* ::Subsection::Closed:: *)
(*Core module*)


(* ::Text:: *)
(*The core module reads the held definitions of the function, infers its flags and their values, and for each combination of values writes the code that is left once the tests are decided: as downvalues of the function or, for a function that calls itself, on new symbols to which the function redirects:*)


(*THE FUNCTION THAT DOES THE WORK.

IDEA. AN ARGUMENT TESTED ONLY TO CHOOSE WHAT TO DO, If[p, ...], Switch[mode, ...], IS A FLAG; THE VALUES IT IS TESTED
AGAINST ARE ITS CASES. FOR EACH COMBINATION OF CASES THE TESTS ARE DECIDED HERE, ONCE: WHAT IS LEFT OF THE CODE BECOMES
A DEFINITION OF ITS OWN, AND A CALL WITH THOSE VALUES GOES STRAIGHT TO IT.

ABOVE, DEFINED ONCE: NEW SYMBOLS, LEFT-HAND SIDES, VALUES, FLAGS, LOGIC, WRITING. OPTIONS: CONTEXT SYMBOLS SET BY Block;
A SECOND Block MAKES ONCE THE FIVE VALUES MADE FROM THEM.

IN THE Module, FIVE STEPS:
 1. FUNCTION: NAME, DOWNVALUES HELD AS {LEFT SIDE, CODE}
 2. GROUPS BY NUMBER OF ARGUMENTS; WHICH GET NEW SYMBOLS
 3. SEPARATOR
 4. EACH GROUP WRITTEN:
    A. NO CALL OF THE FUNCTION: DOWNVALUES ON THE FUNCTION, f[x_, True] := ...
    B. CALLS THE FUNCTION: PER COMBINATION A NEW SYMBOL ON THE OTHER ARGUMENTS, f$$$T[x_] := ..., AND A REDIRECT RULE,
       f[x_, True] :> f$$$T[x]. ALL REDIRECT RULES FIRST, THEN THE CODE: THE NEW SYMBOLS CALL EACH OTHER
 5. OUTPUT: SYMBOLS WITH CHANGED DOWNVALUES

MUST STAY TRUE:
 - EVALUATED HERE: ONLY TESTS ON VALUES AND INERT CODE. AN UNDECIDED TEST STAYS AS WRITTEN
 - EVERY CALL GIVES WHAT IT GAVE: A NEW DOWNVALUE NEVER TAKES A CALL FROM AN EARLIER DEFINITION*)
(*arguments: the function and the four option values*)
iSpecializeDownValues[
	functionSymbol_Symbol,
	givenAdditionalValues:{___List},
	givenEvaluatedFunctions:{___Symbol},
	givenSeparator:Automatic|_String,
	givenMemoizeSetting_]:=
	(*OPTIONS SET FOR THIS CALL*)
	Block[{additionalValues=givenAdditionalValues,evaluatedFunctions=givenEvaluatedFunctions,memoizeSetting=givenMemoizeSetting},
	(*THE FIVE VALUES MADE FROM THEM: ONCE PER CALL*)
	(*a second Block: the first must have set the options*)
	Block[{literalPattern=literalPattern,valuePattern=valuePattern,formPattern=formPattern,
		valueAndFormPattern=valueAndFormPattern,logicRules=logicRules},
	Module[
	{(*1. function and definitions*)
	functionName,redirectRulePattern,previousDownValues,definitions,codeCanMove,takesEarlierCallsQ,
	(*2. to 4. groups, separator, writing*)
	definitionGroups,nameInTheWay,nameSeparator,newSymbol,oldArgumentName,existingLeftSides,redirectRule,redirectRules,
	combinationsToWrite,mostOtherArguments},

(* ---------- 1. FUNCTION AND DEFINITIONS ---------- *)
(*READ HELD: NOTHING EVALUATED WHILE REWRITTEN*)

(*FUNCTION NAME*)
functionName=SymbolName[functionSymbol];

(*OUR EARLIER REDIRECT RULES: KNOWN BY THE SYMBOL THEY SEND TO, NOT BY NAME. NOT READ AS DEFINITIONS; REPLACED*)
(*not one: a call of another function's new symbol, or of a user's symbol named like a new symbol*)
redirectRulePattern=Verbatim[RuleDelayed][_,calledSymbol_Symbol[___]]/;Lookup[allNewSymbols,Unevaluated[calledSymbol]]===functionSymbol;

(*DOWNVALUES BEFORE ANY CHANGE: OUTPUT = WHAT DIFFERS AT THE END*)
(*each new symbol is added before it is cleared*)
previousDownValues=<|functionSymbol->DownValues[functionSymbol]|>;

(*USER DEFINITIONS, {Hold[LEFT SIDE], Hold[CODE]}; EARLIER REDIRECT RULES OUT*)
definitions=Cases[DeleteCases[DownValues[functionSymbol],redirectRulePattern],
	Verbatim[RuleDelayed][Verbatim[HoldPattern][leftSide_],rightSide_]:>{Hold[leftSide],Hold[rightSide]}];

(*CODE MOVABLE TO A NEW SYMBOL? NOT WITH ATTRIBUTES OR OPTIONS*)
(*a new symbol would lack them: OptionValue reads its own symbol's defaults, OptionsPattern takes any number of
arguments*)
codeCanMove=Complement[Attributes[functionSymbol],{Protected,ReadProtected}]==={}&&FreeQ[definitions,OptionsPattern|OptionValue];

(*DOES A NEW DOWNVALUE OVERTAKE AN EARLIER DEFINITION? f[x_, 1], FROM THE SECOND, LANDS BEFORE THE FIRST,
f[x_, k_Integer]. IF SO: REMOVED*)
(*with patterns: yes if any is overtaken; plain: if an overtaken one matches its call; conditions, tests count as true*)
takesEarlierCallsQ[newLeftSide_,earlierLeftSides_]:=
	With[
		(*place of each left side among the function's downvalues, kernel order*)
		{downValuePlaces=First/@PositionIndex[Hold@@@DownValues[functionSymbol][[All,1]]]},
		(*earlier definitions now after the new downvalue*)
		{overtakenLeftSides=Select[earlierLeftSides,Lookup[downValuePlaces,#,0]>Lookup[downValuePlaces,newLeftSide,0]&]},
		(*these and the new one, conditions and pattern tests off*)
		{withoutConditions={overtakenLeftSides,newLeftSide}//.
			{Verbatim[Condition][pattern_,_]:>pattern,Verbatim[PatternTest][pattern_,_]:>pattern}},
		(*some exist, and the new one has a pattern or one of them matches its call*)
		overtakenLeftSides=!={}&&
			(!FreeQ[newLeftSide,_Pattern|_Blank|_BlankSequence|_BlankNullSequence]||
			AnyTrue[withoutConditions[[1]],MatchQ[withoutConditions[[2]],#]&])];

(* ---------- 2. GROUPS ---------- *)
(*SAME NUMBER OF ARGUMENTS: ONE GROUP, SHARED NEW SYMBOLS*)

(*GROUP = {DEFINITIONS, ARGUMENT COUNT, FLAG PLACES, COMBINATIONS}. COMBINATIONS (NEW SYMBOLS) ONLY IF: CALLS THE
FUNCTION, FLAGS WHOLE ARGUMENTS x_ OR x_h, CODE MOVABLE, CASES NAMEABLE*)
definitionGroups=Function[group,
	Module[{
		(*number of arguments*)
		argumentCount=countArguments[group[[1,1]]],
		(*flag places of all its definitions*)
		groupFlagPlaces=Union[Last/@Keys[Join@@group[[All,3]]]],
		groupFlagCases},
	(*kept only if in every definition the flags are among them and each is written x_ or x_h; else none*)
	groupFlagPlaces=If[
		And@@(Function[{heldLeftSide,heldCode,flagCases},
			(*positions of those arguments in this left side*)
			With[{groupFlagPositions=Append[callPosition[heldLeftSide],#]&/@groupFlagPlaces},
				(*every flag is one of them, each is x_ or x_h*)
				Complement[Keys[flagCases],groupFlagPositions]==={}&&
				Complement[groupFlagPositions,Position[heldLeftSide,Verbatim[Pattern][_,blankPattern]]]==={}]]@@@group),
		groupFlagPlaces,{}];
	(*cases of each flag, from the whole group: True, False, then the rest*)
	groupFlagCases=Function[flagPlace,
		SortBy[Union@@Cases[Join@@group[[All,3]],({___,flagPlace}->cases_):>cases],{#=!=True&,#=!=False&}]]/@groupFlagPlaces;
	{group,argumentCount,groupFlagPlaces,
		(*none if: no call of the function, no flag places, code not movable, a case not nameable. A flag with a value
		besides True, False gets otherValues, after its cases: the rules with a value come first*)
		If[FreeQ[group[[All,2]],functionSymbol]||groupFlagPlaces==={}||!codeCanMove||
				!MatchQ[groupFlagCases,{{nameableValuePattern...}...}],
			{},
			(*all combinations; not the one of otherValues alone, which decides nothing*)
			DeleteCases[
				Tuples[If[MemberQ[#,Except[True|False]],Append[#,otherValues],#]&/@groupFlagCases],
				{otherValues..}]]}]]/@
	(*each definition as {left side, code, flags}, gathered by number of arguments*)
	GatherBy[
		Function[{heldLeftSide,heldCode},{heldLeftSide,heldCode,flagsOfDefinition[heldLeftSide,heldCode]}]@@@definitions,
		countArguments@*First];

(* ---------- 3. SEPARATOR ---------- *)
(*Automatic: GROWS RATHER THAN OVERWRITE A USER'S SYMBOL. GIVEN: USED AS IT IS*)

(*FIRST NAME IN THE WAY: A NEW SYMBOL'S NAME WITH DEFINITIONS NOT OURS*)
(*a name without definitions is not in the way; all combinations looked at, also unwritten ones*)
nameInTheWay[candidateSeparator_]:=
	SelectFirst[
		(*names with candidateSeparator*)
		Context[functionSymbol]<>functionName<>candidateSeparator<>nameEnding[#]&/@Join@@definitionGroups[[All,4]],
		(*first that exists, is not ours, and has a value or definitions*)
		NameQ[#]&&ToExpression[#,InputForm,
			Function[existingSymbol,
				!KeyExistsQ[allNewSymbols,Unevaluated[existingSymbol]]&&
				Join[OwnValues[existingSymbol],DownValues[existingSymbol],SubValues[existingSymbol],UpValues[existingSymbol]]=!={},
				HoldAll]]&];

(*GIVEN, OR "$$$" + ONE $ WHILE A NAME IS IN THE WAY, WITH A MESSAGE*)
(*an ending has at most two $ in a row: with Automatic the first three $ are the separator*)
nameSeparator=If[StringQ[givenSeparator],givenSeparator,NestWhile[#<>"$"&,"$$$",StringQ[nameInTheWay[#]]&]];
If[givenSeparator===Automatic&&nameSeparator=!="$$$",separatorWarning[nameInTheWay["$$$"],functionSymbol,nameSeparator]];

(*NEW SYMBOL: CONTEXT + NAME + SEPARATOR + ENDING*)
newSymbol[ending_]:=Symbol[Context[functionSymbol]<>functionName<>nameSeparator<>ending];

(*PAST THE FORMAL SYMBOLS: ARGUMENT NAMED f$arg140*)
(*a symbol of the function's context, whatever the separator; unlike a formal symbol it can have a value*)
oldArgumentName[argumentIndex_]:=Symbol[Context[functionSymbol]<>functionName<>"$arg"<>ToString[argumentIndex]];

(* ---------- 4. WRITING EACH GROUP ---------- *)
(*NO COMBINATIONS: ON THE FUNCTION (A). ELSE: NEW SYMBOLS (B)*)

(*KEPT MEANWHILE: REDIRECT RULES, COMBINATIONS FOR B3, EXISTING LEFT SIDES (NOT OVERWRITTEN), MOST OTHER ARGUMENTS*)
(*left sides without pattern names; those written below are added*)
redirectRules={};
combinationsToWrite={};
existingLeftSides=withoutPatternNames/@definitions[[All,1]];
mostOtherArguments=0;

Function[{group,argumentCount,groupFlagPlaces,combinations},
	If[combinations==={},

		(*WAY A, NO NEW SYMBOLS: A DOWNVALUE ON THE FUNCTION PER COMBINATION OF A DEFINITION'S FLAGS,
		f[x_, True] := ..., TRIED BEFORE f[x_, p_]*)
		(*value stored where it can be; an existing left side is not written over; one that takes earlier calls is
		removed*)
		Function[{heldLeftSide,heldCode,flagCases},
			If[flagCases=!={},
				With[{
					(*one definition per combination; not if the function has its left side*)
					newDefinitions=Select[
						specializedDefinition[heldLeftSide,heldCode,Keys[flagCases],#]&/@Tuples[Values[flagCases]],
						!MemberQ[existingLeftSides,Verbatim[withoutPatternNames[First[#]]]]&],
					(*left sides of the definitions before this one*)
					earlierLeftSides=TakeWhile[definitions[[All,1]],#=!=heldLeftSide&]},
					(*new left sides join the existing*)
					existingLeftSides=Join[existingLeftSides,withoutPatternNames/@newDefinitions[[All,1]]];
					(*written: value or code*)
					Scan[writeStored,newDefinitions];
					(*removed if it takes earlier calls*)
					If[earlierLeftSides=!={},
						Scan[If[takesEarlierCallsQ[#,earlierLeftSides],removeDefinition[#]]&,newDefinitions[[All,1]]]]]]]@@@group,

		(*WAY B, NEW SYMBOLS: ON A SELF-CALLING FUNCTION A DOWNVALUE STILL MATCHES THE FLAGS AT EVERY INNER CALL. SO:
		f$$$T[x_] ON THE OTHER ARGUMENTS, INNER CALLS GO TO IT, f[x_, True] :> f$$$T[x] FOR OUTSIDE CALLS. RULES HERE,
		DEFINITIONS IN B3*)
		(*with otherValues that flag stays an argument: only fixedFlagPlaces get fixedValues*)
		Scan[Function[combination,
			(*flags with a value in this combination, and the values*)
			With[{
				fixedFlagPlaces=Pick[groupFlagPlaces,#=!=otherValues&/@combination],
				fixedValues=DeleteCases[combination,otherValues]},
				{(*new symbol*)
				combinationSymbol=newSymbol[nameEnding[combination]],
				(*other arguments: formal symbols, then f$arg140*)
				otherArgumentNames=Table[
					If[argumentIndex<=Length[formalSymbols],
						formalSymbols[[argumentIndex]],
						oldArgumentName[argumentIndex]],
					{argumentIndex,argumentCount-Length[fixedFlagPlaces]}],
				(*definitions matching the values at these flags*)
				matchingDefinitions=Select[group,
					Function[groupDefinition,
						MatchQ[fixedValues,Extract[groupDefinition[[1]],Append[callPosition[groupDefinition[[1]]],#]&/@fixedFlagPlaces]]]]},
			(*none: nothing written*)
			If[matchingDefinitions=!={},
			(*B1. SYMBOL CLEARED ONCE, OLD DOWNVALUES KEPT*)
			(*once: two groups can share it*)
			If[FreeQ[redirectRules,combinationSymbol],
				AssociateTo[previousDownValues,combinationSymbol->DownValues[combinationSymbol]];ClearAll[combinationSymbol]];
			(*B2. REDIRECT RULE: CALL WITH THE VALUES -> SYMBOL ON THE OTHER ARGUMENTS*)
			redirectRule=Replace[
				{(*call arguments: a pattern per other argument, each value inserted at its flag place*)
				Hold@@Fold[Insert[#1,Last[#2],First[#2]]&,Pattern[#,Blank[]]&/@otherArgumentNames,Transpose[{fixedFlagPlaces,fixedValues}]],
				(*symbol arguments*)
				Hold@@otherArgumentNames},
				(*f[a_, True, b_] :> sym[a, b]*)
				{Hold[callArguments___],Hold[symbolArguments___]}:>
					(HoldPattern[functionSymbol[callArguments]]:>combinationSymbol[symbolArguments])];
			AppendTo[redirectRules,redirectRule];
			(*largest number of other arguments so far*)
			mostOtherArguments=Max[mostOtherArguments,Length[otherArgumentNames]];
			(*B3 LATER: KEPT UNTIL ALL REDIRECT RULES EXIST*)
			(*symbol, flag places, values, definitions*)
			AppendTo[combinationsToWrite,{combinationSymbol,fixedFlagPlaces,fixedValues,matchingDefinitions}]]]],
			combinations]]]@@@definitionGroups;

(*MESSAGE: FORMAL SYMBOLS NOT ENOUGH, f$arg140 USED*)
(*function, most arguments, number of formal symbols, first old name*)
If[mostOtherArguments>Length[formalSymbols],
	argumentsWarning[functionSymbol,mostOtherArguments,Length[formalSymbols],oldArgumentName[Length[formalSymbols]+1]]];

(*B3. NEW SYMBOLS DEFINED: SPECIALIZED, THEN ALL REDIRECT RULES ON LEFT SIDE AND INNER CALLS:
f$$$8[x_] := f$$$4[x]^2, NOT f[x, 4]^2. FUNCTION'S ORDER*)
(*rules tried in their order on the function, otherValues after a value: each left side is taken by its own rule.
Downvalues after those another group gave the symbol. No argument left and "Memoize" applies: keeps its value.
newSymbolsPattern: for the Scan, Map rule*)
With[{newSymbolsPattern=Alternatives@@combinationsToWrite[[All,1]]},
	Function[{combinationSymbol,fixedFlagPlaces,fixedValues,matchingDefinitions},
		DownValues[combinationSymbol]=Join[DownValues[combinationSymbol],
			orderedDownValues[memoizeAppliesQ[fixedFlagPlaces,fixedValues],
				Function[{heldLeftSide,heldCode,flagCases},
					(*specialized for these flags; left side and inner calls sent to the new symbols, outside held data*)
					(replaceOutsideHeldData[ReplaceAll,#,redirectRules]&/@
						specializedDefinition[heldLeftSide,heldCode,Append[callPosition[heldLeftSide],#]&/@fixedFlagPlaces,fixedValues])
					(*Scan[s[#] &, e], Map[s[#] &, e] -> Scan[s, e], Map[s, e], for a new symbol s*)
					/.HoldPattern[(scanOrMap:Scan|Map)[Function[(calledSymbol:newSymbolsPattern)[Slot[1]]],remainingArguments___]]:>
						scanOrMap[calledSymbol,remainingArguments]]@@@matchingDefinitions]]]@@@combinationsToWrite];

(* ---------- 5. OUTPUT ---------- *)

(*REDIRECT RULES FIRST AMONG THE DOWNVALUES; EARLIER ONES REMOVED*)
If[redirectRules=!={},
	DownValues[functionSymbol]=Join[redirectRules,DeleteCases[DownValues[functionSymbol],redirectRulePattern]]];

(*NEW SYMBOLS REMEMBERED. OUTPUT: SYMBOLS WITH CHANGED DOWNVALUES*)
(*the function first, if changed, then the new symbols*)
AssociateTo[allNewSymbols,Thread[Rest[Keys[previousDownValues]]->functionSymbol]];
Select[Keys[previousDownValues],DownValues[#]=!=previousDownValues[#]&]]]]


(* ::Subsection:: *)
(*Main*)


(* ::Subsubsection::Closed:: *)
(*End of context*)


(* ::Text:: *)
(*End the internal context protecting internal code names:*)


End[];
EndPackage[];


(* ::Subsubsection::Closed:: *)
(*Options and function*)


(* ::Text:: *)
(*Options, messages and main function:*)


ClearAll[SpecializeDownValues]

SpecializeDownValues::usage=
"SpecializeDownValues[fun] specializes the definition of the functionn fun on inferred parameter values.";

(*CALLED FUNCTION: READS AND CHECKS THE OPTIONS, HANDS THEM TO iSpecializeDownValues. OUTPUT: CHANGED SYMBOLS*)
(*Output: the function, if it has new downvalues, then the new symbols; {} if nothing changed.
"AdditionalValues": more cases, a list per argument, {{x11, x12, ...}, {x21, ...}, ...}; True, False make a True/False flag.
"EvaluatedFunctions": evaluated on values while specializing.
"NameSeparator": letters, digits, $, also ""; Automatic: "$$$", longer, with a message, while a name is taken.
"Memoize": which argument values keep their value once called: None, "Inferred", "Additional", All.
Redirect rule arguments: 139 formal symbols, then f$arg140, ..., with a message.
Defined after EndPackage, in the context of the file, next to the specialized functions: so no With, Module or Function,
whose variables the kernel renames with a $, a possible name of such a function*)
Options[SpecializeDownValues]={
	"AdditionalValues"->{},
	"EvaluatedFunctions"->{IntegerQ,EvenQ,OddQ,PrimeQ,StringQ,NumberQ,NumericQ,AtomQ,TrueQ,BooleanQ,Positive,Negative,NonNegative,NonPositive,Head,Mod,Abs,Sign,Length,StringLength},
	"NameSeparator"->Automatic,
	"Memoize"->None};

SpecializeDownValues::separator="The symbol `1` has definitions that SpecializeDownValues did not write. The new symbols of `2` have `3` after its name. The option \"NameSeparator\" gives what to use.";
SpecializeDownValues::arguments="The new symbols of `1` take up to `2` arguments, more than the `3` formal symbols. The arguments after these are named `4`, ..., symbols of the context of `1`.";

(*MESSAGE BRIDGES: THE PRIVATE CODE CANNOT NAME THE FUNCTION*)
`SpecializeDownValues`Private`separatorWarning=ResourceFunction["ResourceFunctionMessage"][SpecializeDownValues::separator,##]&;
`SpecializeDownValues`Private`argumentsWarning=ResourceFunction["ResourceFunctionMessage"][SpecializeDownValues::arguments,##]&;

SpecializeDownValues[functionSymbol_Symbol,givenOptions:OptionsPattern[]]:=
	`SpecializeDownValues`Private`iSpecializeDownValues[functionSymbol,
		OptionValue["AdditionalValues"],
		OptionValue["EvaluatedFunctions"],
		OptionValue["NameSeparator"],
		OptionValue["Memoize"]]/;
	`SpecializeDownValues`Private`validOptionsQ[{givenOptions},Options[SpecializeDownValues],
		OptionValue["AdditionalValues"],OptionValue["EvaluatedFunctions"],OptionValue["NameSeparator"],OptionValue["Memoize"]]
		


(* ::Section:: *)
(*Package Footer*)


End[];
EndPackage[];
