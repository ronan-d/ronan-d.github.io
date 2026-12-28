A regular language for English (resp. French) text
==================================================

I've been using markup formats to write my documents for a while now,
in particular Markdown and reStructuredText. While I prefer them over
the "what you see is what you get" tools that I've used, I think they
can still be improved.

One perfectible thing is that, when I'm writing, I mean to write correct
English (or French) text. But my text editor allows me to input any
Unicode string, and many Unicode strings are just not quite correct
English.

Take, for example, the following Unicode string:

.. code-block:: text

   Hello  world

Something is wrong here. We've got two consecutive spaces between "Hello"
and "world". But English text is composed of sequences of words and
spaces are merely a tool to separate the elements of these sequences
and having two spaces in a row does not make much sense.

I believe it must be possible to exclude this kind of awkward Unicode
strings using a `regular language`__. Say :math:`\omega` is a regular
expression that matches an English word and :math:`\sigma` is a regular
expression that matches a space. Then the following regular expression
matches a non-empty sequence of words:

__ https://en.wikipedia.org/wiki/Regular_language


.. math::

   \omega(\sigma \omega)^*

And in particular :code:`Hello  world` (with two spaces) is not matched by this
regular expression.

This does not help much by itself. For one thing, this regular language
is far too limited for the kind of English document I write: I need
punctuation, paragraphs, titles and more. But I hope that this can all
be handled by a bigger still relatively simple regular language.

Another problem is that it's not clear how to use a regular expression
with keyboard input. What's easy is to tell the UTF-8 encoded text files
that match the language from the ones that don't, but I have little use
for that. What I want is an interactive application where all text that's
"in flight" is guaranteed to meet my "correct English" criteria. I'll
be thinking about this.
